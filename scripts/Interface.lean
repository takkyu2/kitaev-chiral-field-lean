module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`Chiral).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Inspect every declaration. Lean emits a partial code generator entry for a
recursive definition and an unsafe implementation of a constructor index. Both
must have a safe local parent. No logical declaration may depend on either. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name)
    (targets : Array Name := #[]) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut logical := #[]
  let mut recursiveCode := 0
  let mut constructorCode := 0
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      let .defnInfo _ := ci | throw (IO.userError s!"Non-definition implementation {n}")
      let .str parent suffix := n | throw (IO.userError s!"Missing parent of {n}")
      let some (.defnInfo decl) := env.constMap[parent]?
        | throw (IO.userError s!"Missing definition for {n}")
      let .safe := decl.safety | throw (IO.userError s!"Non-logical parent of {n}")
      unless locals.contains parent do
        throw (IO.userError s!"Parent must be a safe local definition: {n}")
      if ci.isPartial && suffix == "_unsafe_rec" then
        recursiveCode := recursiveCode + 1
      else if ci.isUnsafe && suffix == "_impl" && parent == .str parent.getPrefix "ctorIdx" then
        constructorCode := constructorCode + 1
      else
        throw (IO.userError s!"Unexpected implementation {n}")
      continue
    logical := logical.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  -- First mark declarations reached by the actual target, then continue the
  -- same audit with the remaining locals. No unused result can introduce an axiom.
  let (_, marked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := targets, checked := {} }
  if !targets.isEmpty then
    let count := (locals.filter fun n => marked.checked.contains n).size
    IO.println s!"The principal theorem reaches {count} local declarations."
    let lines ← IO.FS.lines "scripts/Axioms.lean"
    for l in lines do
      if l.startsWith "#print axioms " then
        let n := (l.drop "#print axioms ".length).toString.toName
        unless locals.contains n do throw (IO.userError s!"Missing audit target {n}")
        let kind := if marked.checked.contains n then "principal" else "additional"
        IO.println s!"{kind} {n}"
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { marked with worklist := logical }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  IO.println s!"{label} audited all {logical.size} logical declarations, including {proofs} theorems and {models} definitions."
  IO.println s!"{label} implementation helpers outside the logical closure: {recursiveCode} recursive, {constructorCode} constructor indices."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  unless names == #[`Kitaev.theorem_I] && defs.isEmpty do
    throw (IO.userError "Expected the single complete target without definition holes")
  let goal := `Kitaev.theorem_I
  let some (.thmInfo q) := challenge.constMap[goal]?
    | throw (IO.userError "Missing independent statement")
  let some (.thmInfo t) := solution.constMap[goal]?
    | throw (IO.userError "Missing theorem in Solution")
  auditAll "Solution" solution locals permitted names
  let some slot := q.value.consumeMData.constName?
    | throw (IO.userError "Expected a single private statement slot")
  let some (.axiomInfo spec) := challenge.constMap[slot]?
    | throw (IO.userError "Expected a statement slot local to the Challenge")
  unless (privateToUserName slot == `Kitaev.requested_statement) &&
      q.levelParams.isEmpty && t.levelParams.isEmpty && spec.type == q.type &&
      !solution.constMap.contains slot && !solution.constMap.contains `Kitaev.requested_statement do
    throw (IO.userError "Unexpected Challenge slot or overlap with the proof")
  let independent := challengeLocals.filter (fun n => n != goal && n != slot)
  auditAll "Challenge model" challenge independent permitted
  IO.println "Independent statement slot is absent from Solution."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.println "Compared the full theorem and its transitive statement dependencies, with no definition holes."
  IO.println "Local diagnostic only. The separate Lake Comparator run replays the exported proof."
