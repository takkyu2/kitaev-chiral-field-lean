module

public import Chiral.TimeFormula

/-!
# The exact Gaussian multiplier and its normalization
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

def bell (a x : ℝ) := exp (-a * x^2)
def mass (a : ℝ) := √(π / a)
def dual (a : ℝ) := 1 / (4*a)

theorem dual_pos (ha : 0 < a) : 0 < dual a := by unfold dual; positivity
theorem dual_dual (ha : 0 < a) : dual (dual a) = a := by
  unfold dual
  field_simp

theorem mass_pos (ha : 0 < a) : 0 < mass a := by unfold mass; positivity
theorem bell_pos (a x : ℝ) : 0 < bell a x := exp_pos _
theorem bell_le_one (ha : 0 ≤ a) (x : ℝ) : bell a x ≤ 1 := by
  rw [bell,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)

theorem bell_int (ha : 0 < a) : Integrable (bell a) := integrable_exp_neg_mul_sq ha
theorem bell_integral (a : ℝ) : ∫ x, bell a x = mass a := integral_gaussian a
theorem bell_cont (a : ℝ) : Continuous (bell a) := by unfold bell; fun_prop

theorem mass_quarter (_ha : 0 < a) : mass (a/4) = 2 * mass a := by
  unfold mass
  rw [show π / (a/4) = 2^2 * (π/a) by ring,sqrt_mul (by norm_num),sqrt_sq (by norm_num)]

theorem mass_inverse (ha : 0 < a) : (mass a)⁻¹ ≤ 1+a := by
  rw [mass,← sqrt_inv,inv_div,sqrt_le_iff]
  have hp := Real.pi_gt_three
  refine ⟨by positivity,(div_le_iff₀ pi_pos).mpr ?_⟩
  exact le_trans (by nlinarith : a ≤ (1+a)^2) (le_mul_of_one_le_right (sq_nonneg _) (by linarith))

theorem bell_transform (ha : 0 < a) (x : ℝ) :
    (∫ u, (bell a u:ℂ) * osc x u) = ↑(mass a * bell (dual a) x) := by
  have hh := fourierIntegral_gaussian (b := a) (by exact ha) (x:ℂ)
  have h₁ (u : ℝ) : (bell a u:ℂ) * osc x u =
      Complex.exp (Complex.I * x * u) * Complex.exp (-(a:ℂ) * (u:ℂ)^2) := by
    rw [bell,osc,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_pow,Complex.ofReal_mul,mul_comm]
    congr 2
    ring
  simp_rw [h₁]
  rw [hh,Complex.ofReal_mul,mass,sqrt_eq_rpow,Complex.ofReal_cpow (by positivity),
    bell,Complex.ofReal_exp,dual]
  push_cast
  congr 2
  ring

end Thermal
end Kitaev
