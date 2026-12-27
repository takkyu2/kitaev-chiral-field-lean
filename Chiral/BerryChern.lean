module

public import Chiral.BerrySides

/-!
# Agreement between integrated projector curvature and the oriented north count
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Bloch
open scoped MatrixOrder

variable {x y κ : ℝ} (hx : Near x) (hy : Near y) (hk : κ ≠ 0)

include hy in
theorem sign_at_zero {p : Coord} (h : f x y (circlePoint p.1) (circlePoint p.2) = 0) :
    κ * S (circlePoint p.1) (circlePoint p.2) = weight x y * (κ * sin p.1) := by
  have hi := S_id x y (circlePoint p.1) (circlePoint p.2) (cp_norm _)
  rw [h,zero_mul,Complex.zero_im,add_zero,sub_zero] at hi
  have he : (circlePoint p.1).im = sin p.1 := Complex.exp_ofReal_mul_I_im _
  rw [he] at hi
  rw [weight]
  field_simp [hy.pos.ne']
  linear_combination κ * hi

theorem chart_A {p : Coord} (h : κ * sin p.1 ≤ 0) : (data hx hy hk).a p ≠ 0 := by
  by_cases hf : f x y (circlePoint p.1) (circlePoint p.2) = 0
  · have hs : κ * S (circlePoint p.1) (circlePoint p.2) ≤ 0 := by
      rw [sign_at_zero hy hf]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(weight_bounds hx hy).1]) h
    have hd := delta_pos hx hy hk (cp_norm p.1) (cp_norm p.2)
    change (occupied x y κ (circlePoint p.1) (circlePoint p.2) 0 0).re ≠ 0
    rw [p00,Complex.ofReal_re,mul_assoc 2 κ]
    have hn := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hd).le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) hs)
    linarith only [hn]
  exact ((data hx hy hk).both (off_nonzero hx hy hk hf)).1

theorem chart_B {p : Coord} (h : 0 ≤ κ * sin p.1) : (data hx hy hk).flip.a p ≠ 0 := by
  by_cases hf : f x y (circlePoint p.1) (circlePoint p.2) = 0
  · have hs : 0 ≤ κ * S (circlePoint p.1) (circlePoint p.2) := by
      rw [sign_at_zero hy hf]
      exact mul_nonneg (by linarith [(weight_bounds hx hy).1]) h
    have hd := delta_pos hx hy hk (cp_norm p.1) (cp_norm p.2)
    change 1 - (occupied x y κ (circlePoint p.1) (circlePoint p.2) 0 0).re ≠ 0
    rw [p00,Complex.ofReal_re,mul_assoc 2 κ]
    have hn := mul_nonneg (inv_pos.mpr hd).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)
    linarith only [hn]
  exact ((data hx hy hk).both (off_nonzero hx hy hk hf)).2

theorem sin_left {p : Coord} (h : p ∈ closedRect (-π) 0) : sin p.1 ≤ 0 :=
  sin_nonpos_of_nonpos_of_neg_pi_le h.1.2 h.1.1

theorem sin_right {p : Coord} (h : p ∈ closedRect 0 π) : 0 ≤ sin p.1 :=
  sin_nonneg_of_nonneg_of_le_pi h.1.1 h.1.2

include hx hy hk in
theorem integral_sign : berry (occupied x y κ) = if 0 < κ then (1:ℝ) else -1 := by
  rw [(data hx hy hk).berry_eq (represents hx hy hk)]
  have hn : (2:ℝ)*π ≠ 0 := by positivity
  rcases hk.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,
      (data hx hy hk).area_opposite
        (fun _ hp => chart_B hx hy hk (mul_nonneg_of_nonpos_of_nonpos h.le (sin_left hp)))
        (fun _ hp => chart_A hx hy hk (mul_nonpos_of_nonpos_of_nonneg h.le (sin_right hp))),
      edge_pi,edge_zero,sub_zero,neg_div,div_self hn]
  rw [ite_eq_left h,
    (data hx hy hk).area_compute
      (fun _ hp => chart_A hx hy hk (mul_nonpos_of_nonneg_of_nonpos h.le (sin_left hp)))
      (fun _ hp => chart_B hx hy hk (mul_nonneg h.le (sin_right hp))),
    edge_pi,edge_zero,zero_sub,neg_neg,div_self hn]

include hx hy hk in
theorem integral_degree : berry (occupied x y κ) = (chern (occupied x y κ) : ℝ) := by
  rw [integral_sign hx hy hk,chern_value hx hy hk]
  split <;> simp

theorem congr_torus {V W : ℂ → ℂ → Op (Fin 2)}
    (h : ∀ z w, ‖z‖ = 1 → ‖w‖ = 1 → W z w = V z w) :
    berry W = berry V := by
  have he : angles W = angles V := by
    ext p i j
    rw [angles,angles,h _ _ (cp_norm _) (cp_norm _)]
  unfold berry curvature angleDeriv
  rw [he]

end Berry
end Kitaev
