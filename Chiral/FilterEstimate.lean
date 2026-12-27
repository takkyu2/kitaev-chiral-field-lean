module

public import Chiral.TimeFormula

/-!
# Polynomial transfer from local dynamics to the two filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

variable {d : Type} [Fintype d] [DecidableEq d] {A Y : Op d} {B : Frame d}
variable {s t g a b : ℝ} {p : ℕ}

theorem two_weights (hg : 0 < g) {F : ℝ → Op d} (n : ℕ)
    (h : ∀ u, ‖F u‖ ≤ (a + b * |u|^p) * |u|^n) :
    ‖∫ u, windowed g F u‖ ≤
      (moment n * a + moment (p+n) * b * timeScale g^p) * timeScale g^n := by
  have hi := ((wave.integrable_pow_mul volume n).mul_const (a*timeScale g^n)).add
    ((wave.integrable_pow_mul volume (p+n)).mul_const (b*timeScale g^(p+n)))
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add ((wave.integrable_pow_mul volume n).mul_const _)
        ((wave.integrable_pow_mul volume (p+n)).mul_const _),
        integral_mul_const,integral_mul_const,pow_add,moment,moment]
    ring
  filter_upwards with u
  rw [windowed,norm_smul]
  apply (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans_eq
  simp only [Pi.add_apply,abs_mul,abs_of_pos (time_pos hg),mul_pow,Real.norm_eq_abs,pow_add]
  ring

theorem anti_bound {F : ℝ → Op d} (hb : 0 ≤ b)
    (h : ∀ u, ‖F u‖ ≤ a + b * |u|^p) (u : ℝ) :
    ‖Complex.I • ∫ z in (0:ℝ)..u, F z‖ ≤ (a + b * |u|^p) * |u|^1 := by
  rw [pow_one,norm_smul,Complex.norm_I,one_mul]
  have he (z : ℝ) (hz : z ∈ Set.uIoc 0 u) : ‖F z‖ ≤ a + b * |u|^p := by
    apply (h z).trans
    have hu : |z| ≤ |u| := by
      rw [Set.mem_uIoc] at hz
      rcases hz with ⟨hz,ht⟩|⟨hz,ht⟩
      · rwa [abs_of_pos hz,abs_of_pos (hz.trans_le ht)]
      rw [abs_of_nonpos ht,abs_of_nonpos (hz.le.trans ht),neg_le_neg_iff]; exact hz.le
    gcongr
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const he

theorem channel_map (ha : A.IsHermitian) (ht : Diagonalizes A B) (hg : 0 < g) (V : Op d)
    (M : Op d →L[ℂ] Op d) (h : ∀ u, ‖M (evolve A u V)‖ ≤ a + b * |u|^p) :
    ‖M (channel A B g V)‖ ≤ moment 0 * a + moment p * b * timeScale g^p := by
  rw [channel_time ha ht hg,← M.integral_comp_comm (window_int hg (evolve_cont A V) (time0 ha V))]
  simp only [windowed,map_smul]
  have hh := two_weights (F := fun u => M (evolve A u V)) (a := a) (b := b) (p := p)
    hg 0 (by simpa only [pow_zero,mul_one] using h)
  simpa only [windowed,Nat.add_zero,pow_zero,mul_one] using hh

theorem generator_map (ha : A.IsHermitian) (ht : Diagonalizes A B) (hg : 0 < g) (V : Op d)
    (M : Op d →L[ℂ] Op d) (hb : 0 ≤ b) (h : ∀ u, ‖M (evolve A u V)‖ ≤ a + b * |u|^p) :
    ‖M (generator A B g V)‖ ≤ (moment 1 * a + moment (p+1) * b * timeScale g^p) * timeScale g := by
  rw [generator_time ha ht hg,← M.integral_comp_comm (window_int hg (timeAnti_cont A V) (time1 ha V))]
  have he (u) : ‖M (timeAnti A V u)‖ ≤ (a + b * |u|^p) * |u|^1 := by
    rw [timeAnti,map_smul,← M.intervalIntegral_comp_comm ((evolve_cont A V).intervalIntegrable _ _)]
    exact anti_bound hb h u
  simpa only [windowed,map_smul,pow_one] using two_weights hg 1 he

theorem from_window {f : ℝ → ℝ} {C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hs : 0 < s)
    (hb : ∀ u, f u ≤ C) (h : ∀ u, |u| ≤ s → f u ≤ a) (p : ℕ) (u : ℝ) :
    f u ≤ a + (C/s^p) * |u|^p := by
  by_cases hu : |u| ≤ s
  · exact (h u hu).trans (le_add_of_nonneg_right (by positivity))
  apply (hb u).trans
  apply le_add_of_nonneg_of_le ha
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.le (not_le.mp hu).le p) (div_nonneg hc (pow_nonneg hs.le p))
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')] at hh

end Frequency
end Kitaev
