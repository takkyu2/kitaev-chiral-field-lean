module

public import Chiral.RibbonState

/-!
# A linear family of purifying columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

abbrev Columns (d : Type) := PiLp 2 (fun _ : Option d => Ket d)

def seed (a : Ket d) (c : d → Ket d) : Option d → Ket d
  | none => a
  | some i => c i

def column (v : Ket d) : Columns d := WithLp.toLp 2 (seed v 0)

def family (a : Ket d) (c : d → Ket d) (X : Op d) : Columns d :=
  WithLp.toLp 2 (fun i => act X (seed a c i))

variable {c : d → Ket d}

omit [DecidableEq d] in
theorem column_norm (v : Ket d) : ‖column v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  simp [column,seed]

theorem family_norm (a : Ket d) (c : d → Ket d) (X : Op d) :
    ‖family a c X‖^2 = ‖act X a‖^2 + ∑ i, ‖act X (c i)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  rfl

theorem family_gap (a : Ket d) (c : d → Ket d) :
    ‖column a - family a c 1‖^2 = ∑ i, ‖c i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  simp [column,family,seed]

omit [Fintype d] [DecidableEq d] in
theorem column_add (v w : Ket d) : column (v+w) = column v+column w := by
  ext i : 1
  cases i with
  | none => rfl
  | some _ => exact (zero_add (0:Ket d)).symm

omit [Fintype d] [DecidableEq d] in
theorem column_scale (z : ℂ) (v : Ket d) : column (z • v) = z • column v := by
  ext i : 1
  cases i with
  | none => rfl
  | some _ => exact (smul_zero z).symm

def assemble (a : Ket d) (c : d → Ket d) : Op d →ₗ[ℂ] Columns d where
  toFun := family a c
  map_add' X Y := by ext i : 1; simp [family,act]
  map_smul' z X := by ext i : 1; simp [family,act]

theorem family_add (a : Ket d) (c : d → Ket d) (X Y : Op d) :
    family a c (X+Y) = family a c X + family a c Y := map_add (assemble a c) _ _

theorem family_sub (a : Ket d) (c : d → Ket d) (X Y : Op d) :
    family a c (X-Y) = family a c X - family a c Y := map_sub (assemble a c) _ _

theorem family_scale (z : ℂ) (a : Ket d) (c : d → Ket d) (X : Op d) :
    family a c (z • X) = z • family a c X := map_smul (assemble a c) _ _

end Ribbon
end Kitaev
