module

public import Chiral.FlipBlock
public import Chiral.LowDivision

/-!
# Even columns and division by powers of the physical Hamiltonian
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {B : Op n} {X Y Z V P : Op d}
variable {R J T W : Op (Duplex d)} {s t a b u w : ℝ} {m : ℕ}

variable {H : Op d}

omit [DecidableEq n] in
theorem first_product (U : n → Op d) (B : Op n) (t : ℝ) (X : Op d) :
    upper X * raised (copyC U) B t = upper (X * raised U B t) := by
  rw [first_raised,upper,upper,← map_mul,raised,raised,form_gamma]
  congr 1
  ext (_|_) (_|_) <;> simp [plus,mul_sub,fromBlocks_multiply]

omit [DecidableEq n] in
theorem first_power (h : H * P = P * raised U B t) (X : Op d) (m : ℕ) :
    upper (X*P) * raised (copyC U) B t ^ m = upper (X * H^m * P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,first_product,mul_assoc _ P,← h]
    simp only [mul_assoc]

omit [DecidableEq n] in
theorem divide_even [Nonempty d] (hp : IsStarProjection P)
    (h : (H-t • (1:Op d)) * P = P * raised U B t)
    (hh : star H = H) (he : Kills H (t+u) Y) (hu : 0 < u)
    (hr : ‖R‖ ≤ 1) (hm : ‖raised (copyC U) B t ^ m * R‖ ≤ b) (X : Op d) :
    ‖upper (X*P)*R‖ ≤ ‖X-Y‖ + ‖Y‖*(u⁻¹)^m*b := by
  obtain ⟨Q,hq,hs⟩ := he.shift.divide
    (by rw [star_sub,star_smul,star_trivial t,star_one,hh]) hu m
  have hv : upper (X*P)*R = upper ((X-Y)*P)*R +
      upper (Q*P) * (raised (copyC U) B t ^ m * R) := by
    rw [← mul_assoc _ _ R,first_power h,← hq,← add_mul,← upper_add,← add_mul,sub_add_cancel]
  rw [hv]
  apply (norm_add_le _ _).trans
  exact add_le_add ((contract_right hr _).trans
    ((upper_norm _).trans (contract_right (proj_norm hp) _)))
    ((norm_mul_le _ _).trans (mul_le_mul
      ((upper_norm _).trans ((contract_right (proj_norm hp) _).trans hs))
      hm (norm_nonneg _) (by positivity)))

theorem even_test (hv : V ∈ unitary (Op d)) (hp : IsStarProjection P)
    (hh : ‖upper (X*P)*R‖ ≤ b) :
    ‖lifted hv (P*(X*X)*P) * topBlock d * R‖ ≤ ‖X‖*b := by
  have he : lifted hv (P*(X*X)*P) * topBlock d = upper (P*X)*upper (X*P) := by
    rw [topBlock,upper,lifted_plus,mul_one,upper_mul]
    simp only [upper,mul_assoc]
  rw [he,mul_assoc]
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((upper_norm _).trans (contract_left (proj_norm hp) _)) hh
    (norm_nonneg _) (norm_nonneg _)

end Shell
end Kitaev
