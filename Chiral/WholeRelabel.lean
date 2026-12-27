module

public import Chiral.WholeWord

/-!
# Wick polynomials under reduction of integer labels modulo the torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

open QuasiFree

def labelAt (L : ℕ) (i : Label) : Spot :=
  (((i.1.1:ZMod L).val,(i.1.2:ZMod L).val),i.2)

theorem label_site (L : ℕ) [NeZero L] (i : Label) : locate L (labelAt L i) = site L i := by
  simp [locate,labelAt,endpoint,corner,site]

theorem contract_map (f : Label → Spot) (M : Spot → Spot → ℂ)
    (A : List Spot → ℂ) (i : Label) (p l : List Label) :
    contract M A (f i) (p.map f) (l.map f) =
      contract (fun i j => M (f i) (f j)) (fun v => A (v.map f)) i p l := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons,contract]
    have hh := ih (p++[j])
    simp only [List.map_append,List.map_cons,List.map_nil] at hh ⊢
    rw [hh]

theorem expansion_map (f : Label → Spot) (M : Spot → Spot → ℂ) (k : ℕ) (l : List Label) :
    expansion M k (l.map f) = expansion (fun i j => M (f i) (f j)) k l := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      have he := contract_map f M (expansion M k) i [] l
      rw [show (fun v => expansion M k (v.map f)) = expansion
          (fun i j => M (f i) (f j)) k from funext ih] at he
      exact he

theorem wick_map (f : Label → Spot) (M : Spot → Spot → ℂ) (l : List Label) :
    wick M (l.map f) = wick (fun i j => M (f i) (f j)) l := by
  rw [wick,List.length_map,expansion_map,wick]

def onGrid (g : Gauge L) (V : Symbol) (i j : Label) :=
  markSign g i * markSign g j *
    (2 * Matter.bundle (waveBasis L (twist g)) (samples L (twist g) V) (site L j) (site L i))

end BulkCAR
end Kitaev
