module

public import Chiral.SpinZero

/-!
# Schwartz-time representation of the exact frequency cutoff
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

def profile : 𝓢(ℝ,ℂ) :=
  (peak.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp peak.contDiff)

def wave : 𝓢(ℝ,ℂ) := 𝓕 profile

theorem profile_apply (x : ℝ) : profile x = peak x := rfl

theorem wave_even (t : ℝ) : wave (-t) = wave t := by
  have h (s : ℝ) : wave s = ∫ x : ℝ, Real.fourierChar (-(x*s)) • profile x := by
    rw [wave,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  rw [h,h,← integral_neg_eq_self (fun x : ℝ => Real.fourierChar (-(x*t)) • profile x)]
  simp only [profile_apply,neg_mul,mul_neg,peak.neg]

def moment (n : ℕ) := ∫ t : ℝ, ‖t‖^n * ‖wave t‖

theorem moment_nn (n : ℕ) : 0 ≤ moment n := integral_nonneg fun _ => by positivity

theorem reverse_profile (u : ℝ) :
    (∫ t : ℝ, wave t * Complex.exp ((2*π*t*u:ℝ) * Complex.I)) = profile u := by
  have he : (𝓕⁻ wave) u = profile u := by rw [wave,fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.inner_apply]
  change wave t * _ = (Real.fourierChar (t*u) : ℂ) * wave t
  rw [Real.fourierChar_apply,← mul_assoc,mul_comm]

theorem wave_integral : ∫ t : ℝ, wave t = 1 := by
  have he := reverse_profile 0
  have hh : peak 0 = 1 := peak.one_of_mem_closedBall (Metric.mem_closedBall_self peak.rIn_pos.le)
  simpa only [profile_apply,hh,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    mul_one,Complex.ofReal_one] using he

def timeScale (g : ℝ) := 2*π/g

def osc (x t : ℝ) := Complex.exp ((t*x:ℝ) * Complex.I)

theorem osc_norm (x t : ℝ) : ‖osc x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem low_time (g x : ℝ) :
    (∫ t : ℝ, wave t * osc x (timeScale g * t)) = (low g x:ℂ) := by
  rw [low,← profile_apply,← reverse_profile]
  apply integral_congr_ae
  filter_upwards with t
  rw [osc,timeScale,show 2*π/g*t*x = 2*π*t*(x/g) by ring]

theorem osc_integrable (g x : ℝ) :
    Integrable (fun t : ℝ => wave t * osc x (timeScale g * t)) := by
  apply (wave.integrable (μ := volume)).norm.mono'
  · exact (wave.continuous.mul (by unfold osc; fun_prop)).aestronglyMeasurable
  filter_upwards with t
  rw [norm_mul,osc_norm,mul_one]

end Frequency
end Kitaev
