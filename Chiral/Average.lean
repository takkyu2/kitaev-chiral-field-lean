module

public import Chiral.Errors

/-!
# Integrating the comparison back to the original torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


open Grid Set MeasureTheory Real

theorem flat_energy (x y : ℝ) :
    twistEnergy (signedShift ex (blank L)) (signedShift ey (blank L)) x y =
      twistEnergy (1 : Op (Cell L)) 1 x y := by
  have he (r : Cell L) : signedShift r (blank L) = dress (Grid.basis L) (diagonal (wave r)) := by
    unfold blank
    simpa [Matter.translate] using translate_basis r 1
  rw [he,he]
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← (dav_integral _ _ _ _).2,← (dav_integral _ _ _ _).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t^2 := pow_pos ht 2
  rw [dav_eq _ _ _ _ ht,dav_eq _ _ _ _ ht,dlog_unit basis_unit,
    ← flat_log hp x y (wave_norm (ey : Cell L)),dlog_diag,dlog_diag]
  congr 1
  apply av_congr
  exact fun _ _ => logP_diag_flat hp x _ (wave_norm ex)

theorem av_shift_le {f g : ℂ → ℝ} {C : ℝ} (hf : Circ f) (hg : Circ g)
    (h : ∀ z : ℂ, ‖z‖ = 1 → f z ≤ g z + C) :
    av f ≤ av g + C := by
  have he := av_mono hf (hg.add (circ_const C)) h
  rwa [av_add hg (circ_const C),av_const] at he

theorem av2_le {f g : ℂ → ℂ → ℝ} {C : ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ w z : ℂ, ‖w‖ = 1 → ‖z‖ = 1 → f w z - g w z ≤ C) :
    av (fun w => av (f w)) - av (fun w => av (g w)) ≤ C := by
  rw [sub_le_iff_le_add']
  apply av_shift_le (circ_of_cont (continuous_av hf)) (circ_of_cont (continuous_av hg))
  intro w hw
  have ha : Continuous (fun z : ℂ => (w,z)) := by fun_prop
  exact av_shift_le (circ_of_cont (hf.comp ha)) (circ_of_cont (hg.comp ha))
    fun z hz => sub_le_iff_le_add'.mp (h w z hw hz)

def potentialZero (x y : ℝ) (u v : Cell L → Bool) (w z : ℂ) := vac x y 0 z w u v

theorem potentialZero_cont (x y : ℝ) (u v : Cell L → Bool) :
    Continuous (Function.uncurry (potentialZero x y u v)) := by
  unfold Function.uncurry potentialZero vac
  simp only [energy_zero]
  exact (singular_cont.comp (by fun_prop)).neg

theorem vac_avg (x y : ℝ) (u v : Cell L → Bool) :
    av (fun w => av (potentialZero x y u v w)) =
      -twistEnergy (signedShift ex u) (signedShift ey v) x y := energy_zero_av _ _ _ _

variable {x y κ : ℝ} {p K : ℕ}

theorem average_bound (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hL : 2*radius K < L) (hp : p ≤ K) (u v : Cell L → Bool) :
    twistEnergy (1 : Op (Cell L)) 1 x y -
      twistEnergy (signedShift ex u) (signedShift ey v) x y ≤
    vac x y κ 1 1 u v - vac x y κ 1 1 (blank L) (blank L) +
      errorBudget κ p K L (negativeFaces u v) := by
  let C := vac x y κ 1 1 u v - vac x y κ 1 1 (blank L) (blank L) +
    errorBudget κ p K L (negativeFaces u v)
  have hh (w z : ℂ) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
      potentialZero x y u v w z - potentialZero x y (blank L) (blank L) w z ≤ C := by
    have h := (abs_le.mp (relative_error hx hy hk hz hw hL hp u v)).1
    unfold potentialZero C
    linarith only [h]
  have hb := av2_le (potentialZero_cont x y u v) (potentialZero_cont x y _ _) hh
  rw [vac_avg,vac_avg,flat_energy,neg_sub_neg] at hb
  exact hb

theorem finite_estimate (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hL : 2*radius K < L) (hp : p ≤ K) (u v : Cell L → Bool) :
    x^2*y^2*(negativeFaces u v : ℝ) / (6480 * π * (6/5)^5) -
      errorBudget κ p K L (negativeFaces u v) ≤
    energy x y κ (signedShift ex u) (signedShift ey v) -
      energy x y κ (signedShift ex (blank L)) (signedShift ey (blank L)) := by
  have h := (periodic_flux (by norm_num : (1:ℝ)≤6/5)
    (pow_le_pow_left₀ hx.pos.le hx.2 2) (pow_le_pow_left₀ hy.pos.le hy.2 2) u v).trans
    (average_bound hx hy hk hL hp u v)
  simpa only [vac,one_smul] using sub_le_iff_le_add.mpr h

end Patch
end Kitaev
