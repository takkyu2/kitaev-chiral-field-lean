module

public import Chiral.Identification

/-!
# The product of three field components at fixed magnetic amplitude
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

theorem three_product (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) hz
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by positivity)
  linarith only [h₁,h₂]

theorem product_third (hk : 0 < Q.energy) :
    27*|Coupled.product Q.field| ≤ Q.amp^3 := by
  rw [Coupled.product,abs_mul,abs_mul]
  refine (three_product _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  simp only [Input.amp,magSize,Input.field,Coupled.normalize,abs_div,abs_of_pos hk,add_div]

end Claim
end Kitaev
