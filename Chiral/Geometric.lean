module

public import Chiral.Grid

/-!
# A positive trigonometric polynomial localizing a shifted grid
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Grid
open ZMod Real

variable {L : ℕ} [NeZero L]


def damping (m : ℕ) : ℝ := m/(m+1 : ℝ)

theorem damp_range (m : ℕ) : 0 ≤ damping m ∧ damping m ≤ 1 := by
  unfold damping
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem damp_half {m : ℕ} (hm : 0 < m) : damping m ^ m ≤ 1/2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : damping m = (1 + (m:ℝ)⁻¹)⁻¹ := by
    unfold damping
    field_simp
  have h := one_add_mul_le_pow
    (show -2 ≤ (m:ℝ)⁻¹ by linarith [inv_nonneg.mpr hm'.le]) m
  rw [mul_inv_cancel₀ hm'.ne'] at h
  rw [he,inv_pow,one_div]
  simpa only [one_div] using one_div_le_one_div_of_le
    (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (1 + (m : ℝ)⁻¹)^m by linarith)

def geometric (m : ℕ) (z a : ℂ) :=
  ‖∑ j ∈ Finset.range m, ((damping m : ℂ) * z * star a)^j‖^2

theorem geometric_nonneg (m : ℕ) (z a : ℂ) : 0 ≤ geometric m z a := sq_nonneg _

variable {m : ℕ} {z a : ℂ}

theorem geometric_sum (hm : m ≤ L) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    ∑ i : ZMod L, geometric m (z*root i) a ≤ (L:ℝ)*m := by
  let c := (damping m : ℂ) * z * star a
  have hc : ‖c‖ ≤ 1 := by
    simpa only [c,norm_mul,norm_star,hz,ha,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (damp_range m).1,mul_one] using (damp_range m).2
  have he (i : ZMod L) :
      geometric m (z*root i) a = ‖polySum m (fun j => c^j) (root i)‖^2 := by
    unfold geometric polySum
    rw [show (damping m:ℂ) * (z*root i) * star a = c*root i by unfold c; ring]
    simp only [mul_pow]
  simp_rw [he]
  rw [parseval hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      pow_le_one₀ (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc)
    _ = _ := by simp

theorem geometric_lower (hm : 0 < m) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    (m:ℝ)^2 ≤ 8 * geometric m z a * (1 + (m:ℝ)^2 * ‖z-a‖^2) := by
  let c := (damping m:ℂ) * z * star a
  let s := ∑ j ∈ Finset.range m, c^j
  have hn : ‖c‖ = damping m := by
    simp [c,hz,ha,Real.norm_eq_abs,abs_of_nonneg (damp_range m).1]
  have hb : 1/2 ≤ ‖s‖ * ‖c-1‖ := by
    rw [← norm_mul,show s*(c-1) = c^m-1 from geom_sum_mul c m,norm_sub_rev]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one,norm_pow,hn]
    linarith only [damp_half hm]
  have hd : (m:ℝ) * (1-damping m) ≤ 1 := by
    rw [show (m:ℝ) * (1-damping m) = damping m by unfold damping; field_simp; ring]
    exact (damp_range m).2
  have hdiff : ‖c-1‖ ≤ 1-damping m + ‖z-a‖ := by
    have he : c-1 = (↑(damping m - 1 : ℝ) : ℂ) * z * star a + (z-a) * star a := by
      unfold c
      push_cast
      linear_combination FluxBound.scalar_phase a ha
    rw [he]
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [norm_mul,norm_mul,norm_mul,norm_star,ha,hz,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (damp_range m).2)]
    ring
  have hL : (m:ℝ) * ‖c-1‖ ≤ 1 + (m:ℝ)*‖z-a‖ :=
    (mul_le_mul_of_nonneg_left hdiff (by positivity : (0:ℝ) ≤ m)).trans
      (by rw [mul_add]; gcongr)
  have hq : ((m:ℝ) * ‖c-1‖)^2 ≤ 2*(1 + (m:ℝ)^2 * ‖z-a‖^2) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) hL 2) ?_
    nlinarith only [sq_nonneg (1-(m:ℝ)*‖z-a‖)]
  change (m:ℝ)^2 ≤ 8 * ‖s‖^2 * (1 + (m:ℝ)^2 * ‖z-a‖^2)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb 2)
    (sq_nonneg (m:ℝ))
  nlinarith only [hh,mul_le_mul_of_nonneg_left hq (sq_nonneg ‖s‖)]

end Grid
end Kitaev
