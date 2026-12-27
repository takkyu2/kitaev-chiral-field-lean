module

public import Chiral.Dynamics

/-!
# Exact scalar time integral for the inverse frequency factor
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

def primitive (x u : ℝ) := Complex.I * ∫ t in (0:ℝ)..u, osc x t

theorem prim_eq (x u : ℝ) :
    primitive x u * (x:ℂ) = osc x u - 1 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => osc_deriv x t)
    (((osc_cont x).mul continuous_const).intervalIntegrable 0 u)
  rw [intervalIntegral.integral_mul_const,osc_zero] at hh
  rw [← hh,primitive]
  ring

theorem prim_zero (u : ℝ) : primitive 0 u = Complex.I * u := by
  have hh : osc 0 = fun _ => 1 := by funext t; simp [osc]
  rw [primitive,hh,intervalIntegral.integral_const,sub_zero,← Complex.coe_smul,smul_eq_mul,mul_one]

theorem prim_neg (g t : ℝ) :
    wave (-t) * primitive 0 (timeScale g * (-t)) = -(wave t * primitive 0 (timeScale g * t)) := by
  rw [wave_even,prim_zero,prim_zero,mul_neg,Complex.ofReal_neg,mul_neg,mul_neg]

theorem weight_time (g x : ℝ) :
    (∫ t : ℝ, wave t * primitive x (timeScale g * t)) = (weight g x:ℂ) := by
  by_cases hx : x = 0
  · subst x
    have ht := integral_neg_eq_self (fun t : ℝ => wave t * primitive 0 (timeScale g * t)) volume
    simp only [prim_neg,integral_neg] at ht
    rw [neg_eq_self.mp ht]
    simp [weight]
  apply mul_right_cancel₀ (show (x:ℂ) ≠ 0 by exact_mod_cast hx)
  rw [← integral_mul_const]
  simp_rw [mul_assoc,prim_eq,mul_sub,mul_one]
  rw [integral_sub (osc_integrable g x) wave.integrable,low_time,wave_integral,
    weight,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_mul_cancel₀ _
      (show (x:ℂ) ≠ 0 by exact_mod_cast hx)]

theorem time_pos {g : ℝ} (hg : 0 < g) : 0 < timeScale g := by unfold timeScale; positivity

end Frequency
end Kitaev
