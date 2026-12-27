module

public import Chiral.Nodes

/-!
# Uniform bulk gap and the cubic error of the reference mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

def bulkGap (x y κ : ℝ) :=
  sInf ((fun p : ℂ × ℂ => 2*delta x y κ p.1 p.2) '' torus)

def leading (x y κ : ℝ) := 4*|κ| *strength x y

variable {x y κ : ℝ} {z w : ℂ}

theorem posNode_mem (hx : Near x) (hy : Near y) : posNode x y ∈ torus :=
  ⟨norm_node hx hy, by simp [posNode,norm_node hy hx]⟩

theorem negNode_mem (hx : Near x) (hy : Near y) : negNode x y ∈ torus :=
  ⟨by simp [negNode,norm_node hx hy],norm_node hy hx⟩

theorem delta_sq (x y κ : ℝ) (z w : ℂ) :
    (delta x y κ z w)^2 = ‖f x y z w‖^2 + (2*κ*S z w)^2 :=
  Real.sq_sqrt (by unfold deltaSq; positivity)

theorem delta_nn (x y κ : ℝ) (z w : ℂ) : 0 ≤ delta x y κ z w := Real.sqrt_nonneg _

theorem leading_pos (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    0 < leading x y κ :=
  mul_pos (mul_pos (by norm_num) (abs_pos.mpr hk))
    (zero_lt_one.trans_le (strength_bounds hx hy).1)

theorem leading_at_node (hx : Near x) (hy : Near y) (κ : ℝ) :
    2 * delta x y κ (node x y) (star (node y x)) = leading x y κ := by
  rw [delta,deltaSq,node_zero hx hy,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    Real.sqrt_sq_eq_abs,S_node hx hy,abs_mul,abs_mul,abs_of_nonneg
      (zero_le_one.trans (strength_bounds hx hy).1),abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold leading
  ring

theorem mass_bound (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (κ : ℝ) :
    leading x y κ / (1 + (106*κ)^2) ≤ 2*delta x y κ z w := by
  have ha := (abs_le.mp (off_shell hx hy hz hw)).1
  have hb : 2*|κ| * strength x y ≤ |2*κ*S z w| + 106*|κ| * ‖f x y z w‖ := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg κ)]
  have hd := delta_nn x y κ z w
  have hc : (|2*κ*S z w| + 106*|κ| * ‖f x y z w‖)^2 ≤
      (1+(106*κ)^2)*delta x y κ z w ^ 2 := by
    rw [delta_sq,show (106*κ)^2 = (106*|κ|)^2 by rw [mul_pow,mul_pow,sq_abs],
      ← sq_abs (2*κ*S z w)]
    nlinarith only [sq_nonneg (‖f x y z w‖ - 106*|κ| * |2*κ*S z w|)]
  have he : |2*κ*S z w| + 106*|κ| * ‖f x y z w‖ ≤
      (1+(106*κ)^2)*delta x y κ z w := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow]
    exact le_trans hc (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide)) (sq_nonneg _))
  rw [div_le_iff₀ (by positivity),leading]
  linarith only [hb.trans he]

theorem gap_lower (hx : Near x) (hy : Near y) (κ : ℝ) :
    leading x y κ / (1 + (106*κ)^2) ≤ bulkGap x y κ := by
  refine le_csInf ⟨_,posNode x y,posNode_mem hx hy,rfl⟩ ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mass_bound hx hy hp.1 hp.2 κ

theorem gap_le {p : ℂ × ℂ} (hp : p ∈ torus) (x y κ : ℝ) :
    bulkGap x y κ ≤ 2*delta x y κ p.1 p.2 := by
  refine csInf_le ⟨0,?_⟩ ⟨p,hp,rfl⟩
  rintro _ ⟨p,_,rfl⟩
  exact mul_nonneg (by norm_num) (delta_nn _ _ _ _ _)

theorem gap_upper (hx : Near x) (hy : Near y) (κ : ℝ) :
    bulkGap x y κ ≤ leading x y κ :=
  (gap_le (posNode_mem hx hy) x y κ).trans_eq (leading_at_node hx hy κ)

theorem gap_positive (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    0 < bulkGap x y κ :=
  lt_of_lt_of_le (div_pos (leading_pos hx hy hk) (by positivity)) (gap_lower hx hy κ)

theorem delta_pos (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    0 < delta x y κ z w := by
  have h := gap_le (p := (z,w)) ⟨hz,hw⟩ x y κ
  dsimp only at h
  linarith only [h,gap_positive hx hy hk]

theorem gap_cubic (hx : Near x) (hy : Near y) (κ : ℝ) :
    0 ≤ leading x y κ - bulkGap x y κ ∧
      leading x y κ - bulkGap x y κ ≤ 134832*|κ|^3 := by
  refine ⟨sub_nonneg.mpr (gap_upper hx hy κ),?_⟩
  have h := (div_le_iff₀ (by positivity)).mp (gap_lower hx hy κ)
  have he : bulkGap x y κ ≤ 12 * |κ| := by
    refine (gap_upper hx hy κ).trans ?_
    unfold leading
    linarith only [mul_le_mul_of_nonneg_left (strength_bounds hx hy).2 (abs_nonneg κ)]
  have hs : (106*κ)^2 = 106^2 * |κ|^2 := by rw [mul_pow,sq_abs]
  rw [hs] at h
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg |κ|)]

end Bloch
end Kitaev
