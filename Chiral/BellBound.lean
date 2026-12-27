module

public import Chiral.Bell

/-!
# A dimension-free propagation estimate for Gaussian time filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

theorem radial_bound (ha : 0 < a) (v r x : ℝ) :
    bell a x * exp (v*|x|-r) ≤ bell (a/4) x * exp (2 * dual a * v^2-r) := by
  rw [bell,bell,← exp_add,← exp_add,exp_le_exp,dual]
  field_simp
  nlinarith [sq_nonneg (a*|x|-v),sq_abs x,sq_nonneg (a*x)]

theorem integral_light {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (ha : 0 < a) (hc : 0 ≤ s)
    (h : ∀ x, ‖f x‖ ≤ bell a x * (s * exp (v*|x|-r))) :
    ‖∫ x, f x‖ ≤ mass a * (2*s * exp (2 * dual a * v^2-r)) := by
  have hi := (bell_int (show 0 < a/4 by positivity)).mul_const
    (s * exp (2 * dual a * v^2-r))
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq
  · rw [integral_mul_const,bell_integral,mass_quarter ha]
    ring
  filter_upwards with x
  apply (h x).trans
  rw [mul_left_comm,mul_left_comm (bell (a/4) x)]
  exact mul_le_mul_of_nonneg_left (radial_bound ha v r x) hc

end Thermal
end Kitaev
