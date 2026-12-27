module

public import Chiral.CornerNorm
public import Chiral.ExchangeColumns

/-!
# Norm-preserving doubled spin representation and its two vacuum equations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {X Y R F P V : Op d} {B : Op n}

abbrev Duplex (d : Type) := (d ⊕ d) × (d ⊕ d)
def copyC (U : n → Op d) (i : n) : Op (Duplex d) := left (gamma U i)
def copyD (U : n → Op d) (i : n) : Op (Duplex d) := grade d ⊗ₖ gamma U i
def couple (Y F : Op d) := plus Y ⊗ₖ plus F

omit [Fintype n] [DecidableEq n] in
theorem copies (h : Legs U) : Pair (copyC U) (copyD U) := (gamma_graded h).tensor

theorem couple_norm (hf : IsStarProjection F) (hn : F ≠ 0) (Y : Op d) :
    ‖couple Y F‖ = ‖Y‖ := by
  have hu : plus F ≠ 0 := by
    intro he
    have hv := congrArg norm he
    rw [norm_plus,norm_zero] at hv
    exact hn (norm_eq_zero.mp hv)
  rw [couple,norm_corner (plus_proj hf) hu,norm_plus]

omit [DecidableEq n] in
theorem gamma_column (U : n → Op d) (A : Op n) (i : n) (Y : Op d) :
    row (gamma U) A i * plus Y = fromBlocks 0 0 (row U A i * Y) 0 := by
  simp only [Majorana.row,Finset.sum_mul,Matrix.smul_mul,gamma,plus,fromBlocks_multiply]
  ext (_|_) (_|_) <;> simp [Matrix.sum_apply]

omit [DecidableEq n] in
theorem copy_row (U : n → Op d) (A : Op n) (i : n) (Y F : Op d) :
    row (copyC U) A i * couple Y F = (row (gamma U) A i * plus Y) ⊗ₖ plus F := by
  have h : row (copyC U) A i = left (row (gamma U) A i) := by
    simp only [Majorana.row,copyC,map_sum,map_smul]
  rw [h,left_app,couple,← mul_kronecker_mul,one_mul]

omit [DecidableEq n] in
theorem copy_empty (he : EmptyRows U B F) (Y : Op d) :
    EmptyRows (copyD U) B (couple Y F) := by
  intro i
  have ht : row (copyD U) B i = grade d ⊗ₖ row (gamma U) B i := by
    simp only [Majorana.row,copyD]
    ext
    simp [Matrix.sum_apply,Finset.mul_sum,mul_left_comm]
  rw [ht,couple,← mul_kronecker_mul,gamma_column,he i,fromBlocks_zero,kronecker_zero]

variable {L : ℕ} [NeZero L] {p : Cell L} {r : ℕ} {b : ℝ}

theorem copy_faint {U : Pin L → Op d} {B : Op (Pin L)} (hf : IsStarProjection F) (hn : F ≠ 0)
    (hc : Faint U B p r Y b) : Faint (copyC U) B p r (couple Y F) b := by
  intro i hi
  rw [copy_row,norm_corner (plus_proj hf) (by
    intro he
    have hv := congrArg norm he
    rw [norm_plus,norm_zero] at hv
    exact hn (norm_eq_zero.mp hv)),gamma_column,lower_norm]
  exact hc i hi

def lifted (hv : V ∈ unitary (Op d)) (X : Op d) := left (extend hv X)

theorem lift_apply (hv : V ∈ unitary (Op d)) (X P F : Op d) :
    lifted hv X * couple P F = couple (X*P) F := by
  rw [lifted,left_app,couple,couple,← mul_kronecker_mul,one_mul]
  simp [extend_apply,plus,fromBlocks_multiply]

theorem lift_norm (hv : V ∈ unitary (Op d)) (X : Op d) : ‖lifted hv X‖ ≤ ‖X‖ :=
  (NonUnitalStarAlgHom.norm_apply_le left (extend hv X)).trans (NonUnitalStarAlgHom.norm_apply_le (extend hv) X)

end Shell
end Kitaev
