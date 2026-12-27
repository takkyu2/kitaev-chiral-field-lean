module

public import Chiral.Symbol

/-!
# Exact node pair, oriented mass and a uniform off-shell bound
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

variable {x y κ : ℝ} {z w : ℂ}

theorem centers (hx : Near x) (hy : Near y) :
    1+x*center x y+y*center y x = 0 := by
  linarith only [center_eq hx y,center_eq hy x]

theorem heights (hx : Near x) (hy : Near y) :
    x * height x y = y * height y x := by
  have hh : (x * height x y)^2 = (y * height y x)^2 := by
    rw [mul_pow,mul_pow,height_sq hx hy,height_sq hy hx]
    linear_combination -1/2 * (x*center x y - y*center y x - 1) * center_eq hx y -
      1/2 * (x*center x y - y*center y x + 1) * center_eq hy x
  have ha := mul_pos hx.pos (lt_of_lt_of_le (by norm_num) (height_lower hx hy))
  have hb := mul_pos hy.pos (lt_of_lt_of_le (by norm_num) (height_lower hy hx))
  nlinarith only [ha,hb,hh]

theorem node_zero (hx : Near x) (hy : Near y) :
    f x y (node x y) (star (node y x)) = 0 := by
  apply Complex.ext
  · simp [f,centers hx hy]
  simp [f]
  linarith [heights hx hy]

theorem f_star (x y : ℝ) (z w : ℂ) :
    f x y (star z) (star w) = star (f x y z w) := by simp [f]

theorem S_star (z w : ℂ) : S (star z) (star w) = -S z w := by
  simp [S,Complex.mul_im]; ring

theorem f_unique (hy : Near y) {w' : ℂ} (h : f x y z w = 0) (h' : f x y z w' = 0) :
    w = w' :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hy.pos.ne') (add_left_cancel
    (show (1 : ℂ)+x*z+y*w = 1+x*z+y*w' from h.trans h'.symm))

def posNode (x y : ℝ) := (node x y,star (node y x))
def negNode (x y : ℝ) := (star (node x y),node y x)

theorem node_cases (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : f x y z w = 0) : (z,w) = posNode x y ∨ (z,w) = negNode x y := by
  have hh := near_node hx hy hz hw
  have he (a : ℂ) : ‖z-a‖ ≤ 0 ↔ z = a := by
    exact ⟨fun h => sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))),
      fun h => by simp [h]⟩
  rw [h,norm_zero,mul_zero,he,he] at hh
  rcases hh with rfl | rfl
  · exact Or.inl (Prod.ext rfl (f_unique hy h (node_zero hx hy)))
  have hn := congrArg star (node_zero hx hy)
  rw [← f_star,star_star,star_zero] at hn
  exact Or.inr (Prod.ext rfl (f_unique hy h hn))

theorem S_id (x y : ℝ) (z w : ℂ) (hz : ‖z‖ = 1) :
    y * S z w = (x+y+1) * z.im + (f x y z w * star z).im - (f x y z w).im := by
  rw [f,add_mul _ _ (star z),add_mul _ _ (star z),one_mul,mul_assoc (x:ℂ),FluxBound.scalar_phase _ hz,mul_one,
    mul_assoc (y:ℂ)]
  simp [S]
  ring

theorem weight_bounds (hx : Near x) (hy : Near y) :
    2 ≤ weight x y ∧ weight x y ≤ 5 := by
  rw [weight, le_div_iff₀ hy.pos,div_le_iff₀ hy.pos]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem S_node (hx : Near x) (hy : Near y) :
    S (node x y) (star (node y x)) = strength x y := by
  apply mul_left_cancel₀ hy.pos.ne'
  rw [S_id _ _ _ _ (norm_node hx hy),node_zero hx hy,zero_mul,Complex.zero_im,
    add_zero,sub_zero,node_im,strength,weight,← mul_assoc,mul_div_cancel₀ _ hy.pos.ne']

theorem strength_bounds (hx : Near x) (hy : Near y) :
    1 ≤ strength x y ∧ strength x y ≤ 3 := by
  constructor
  · exact le_trans (by norm_num : (1:ℝ) ≤ 2 * (1/2)) (mul_le_mul
      (weight_bounds hx hy).1 (height_lower hx hy) (by norm_num) (by linarith
        [(weight_bounds hx hy).1]))
  rw [← S_node hx hy]
  exact le_trans (le_abs_self _) (S_bound (norm_node hx hy) (by rw [norm_star,norm_node hy hx]))

theorem magnitude_z (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    abs (|z.im| - height x y) ≤ 10 * ‖f x y z w‖ := by
  have h : 0 < height x y := lt_of_lt_of_le (by norm_num) (height_lower hx hy)
  rcases near_node hx hy hz hw with ha|ha
  · have he := (Complex.abs_im_le_norm _).trans ha
    rw [Complex.sub_im,node_im] at he
    exact le_trans (by simpa [abs_of_pos h] using abs_abs_sub_abs_le_abs_sub z.im (height x y)) he
  have he := (Complex.abs_im_le_norm _).trans ha
  rw [Complex.sub_im,Complex.star_def,Complex.conj_im,node_im] at he
  exact le_trans (by simpa only [abs_neg,abs_of_pos h] using
    abs_abs_sub_abs_le_abs_sub z.im (-(height x y))) he

theorem off_shell (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    abs (|S z w| - strength x y) ≤ 53 * ‖f x y z w‖ := by
  have h : |S z w - weight x y * z.im| ≤ 3*‖f x y z w‖ := by
    apply le_of_mul_le_mul_left _ hy.pos
    rw [← abs_of_pos hy.pos,← abs_mul,abs_of_pos hy.pos,mul_sub,S_id x y z w hz,
      ← mul_assoc y (weight x y),weight,mul_div_cancel₀ _ hy.pos.ne',sub_right_comm,
      add_sub_cancel_left]
    have hh := Complex.abs_im_le_norm (f x y z w * star z)
    rw [norm_mul,norm_star,hz,mul_one] at hh
    refine le_trans (abs_sub _ _) ?_
    nlinarith only [hh,Complex.abs_im_le_norm (f x y z w),
      mul_le_mul_of_nonneg_right hy.1 (norm_nonneg (f x y z w)),norm_nonneg (f x y z w)]
  have he := (abs_abs_sub_abs_le_abs_sub _ _).trans h
  have hn : 0 ≤ weight x y := by linarith [(weight_bounds hx hy).1]
  rw [abs_mul,abs_of_nonneg hn] at he
  have hg : |weight x y * |z.im| - strength x y| ≤ 5*(10 * ‖f x y z w‖) := by
    rw [strength,← mul_sub,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul (weight_bounds hx hy).2 (magnitude_z hx hy hz hw)
      (abs_nonneg _) (by norm_num)
  exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add he hg) (by linarith))

end Bloch
end Kitaev
