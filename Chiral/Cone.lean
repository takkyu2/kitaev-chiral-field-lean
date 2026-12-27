module

public import Chiral.PhaseAverage

/-!
# Uniform Dirac geometry in a closed neighbourhood of the isotropic point
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

def node (x y : ℝ) : ℂ := ⟨center x y, height x y⟩

variable {x y : ℝ} {z w : ℂ}

theorem Near.pos (hx : Near x) : 0 < x := by linarith [hx.1]

theorem center_eq (hx : Near x) (y : ℝ) :
    2*x*center x y = y^2-x^2-1 := by
  have := hx.pos
  unfold center
  field_simp

theorem center_range (hx : Near x) (hy : Near y) :
    -(4/5) ≤ center x y ∧ center x y ≤ 0 := by
  have h : 0 < 2*x := by have := hx.pos; positivity
  unfold center
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · nlinarith only [hx.1,hx.2,hy.1,sq_nonneg (y-4/5),mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  nlinarith [hx.1,hy.1,hy.2]

theorem height_sq (hx : Near x) (hy : Near y) :
    height x y ^ 2 = 1-center x y ^ 2 := by
  obtain ⟨h,h'⟩ := center_range hx hy
  exact Real.sq_sqrt (by nlinarith)

theorem height_lower (hx : Near x) (hy : Near y) :
    1/2 ≤ height x y := by
  obtain ⟨h,h'⟩ := center_range hx hy
  have hm : 0 ≤ height x y := sqrt_nonneg _
  nlinarith [height_sq hx hy]

@[simp] theorem node_re (x y : ℝ) : (node x y).re = center x y := rfl
@[simp] theorem node_im (x y : ℝ) : (node x y).im = height x y := rfl

theorem norm_node (hx : Near x) (hy : Near y) : ‖node x y‖ = 1 := by
  have h : ‖node x y‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,node_re,node_im,← sq,← sq,height_sq hx hy]
    ring
  nlinarith [norm_nonneg (node x y)]

theorem norm_sum (hz : ‖z‖ = 1) (x : ℝ) :
    ‖(1:ℂ)+x*z‖^2 = 1+x^2+2*x*z.re := by
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    hz,mul_one,sq_abs,one_mul,Complex.conj_re,Complex.re_ofReal_mul]
  ring

theorem f_flip (x y : ℝ) (z w : ℂ) : f y x w z = f x y z w := by
  unfold f; ring

theorem center_estimate (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    4 * |z.re - center x y| ≤ 10 * ‖f x y z w‖ := by
  have hb : ‖(1:ℂ)+x*z‖ + y ≤ 4 := by
    have h := norm_add_le (1:ℂ) (x*z)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.pos,hz,mul_one] at h
    linarith [hx.2,hy.2]
  have ha : |‖(1:ℂ)+x*z‖ - y| ≤ ‖f x y z w‖ := by
    have h := abs_norm_sub_norm_le ((1:ℂ)+x*z) (-(y*w))
    rw [norm_neg,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hy.pos,sub_neg_eq_add] at h
    exact h
  have he : (‖(1:ℂ)+x*z‖ - y)*(‖(1:ℂ)+x*z‖ + y) = 2*x*(z.re-center x y) := by
    rw [mul_comm (_ - _) (_ + _),← sq_sub_sq, norm_sum hz, mul_sub,center_eq hx y]
    ring
  have h := mul_le_mul ha hb (by have := hy.pos; positivity) (norm_nonneg _)
  rw [← abs_of_nonneg (show 0 ≤ ‖(1:ℂ)+x*z‖+y by have := hy.pos; positivity),
    ← abs_mul, he, abs_mul (2*x), abs_of_pos (by have := hx.pos; positivity : 0 < 2*x)] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right hx.1 (abs_nonneg (z.re-center x y))]

theorem chord_product {a : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    ‖z-a‖ * ‖z-star a‖ = 2 * |z.re-a.re| := by
  have hr (u : ℂ) : (2:ℂ)*u.re = u+star u := by
    apply Complex.ext <;> simp; ring
  have he : (z-a)*(z-star a) = z * (2 * (↑(z.re-a.re : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub,mul_sub (2 : ℂ),hr,hr]
    linear_combination FluxBound.scalar_phase a ha - FluxBound.scalar_phase z hz
  rw [← norm_mul,he,norm_mul,hz,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem near_node (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z-node x y‖ ≤ 10 * ‖f x y z w‖ ∨ ‖z-star (node x y)‖ ≤ 10 * ‖f x y z w‖ := by
  have he := chord_product hz (norm_node hx hy)
  rw [node_re] at he
  have hh : 1 ≤ ‖z-node x y‖ + ‖z-star (node x y)‖ := by
    have h := norm_sub_le (z-star (node x y)) (z-node x y)
    rw [show z - star (node x y) - (z - node x y) = node x y - star (node x y) by abel,
      add_comm] at h
    have hm := Complex.abs_im_le_norm (node x y - star (node x y))
    rw [Complex.sub_im, Complex.star_def,Complex.conj_im,node_im,← Complex.star_def] at hm
    exact (by linarith [height_lower hx hy,le_abs_self (height x y - -height x y)] :
      (1:ℝ) ≤ ‖node x y-star (node x y)‖).trans h
  have h := center_estimate hx hy hz hw
  rcases le_total (1/2 : ℝ) ‖z-node x y‖ with h'|h'
  · right
    nlinarith only [he,h,mul_le_mul_of_nonneg_right h' (norm_nonneg (z-star (node x y)))]
  left
  nlinarith only [he,h,mul_le_mul_of_nonneg_right
    (show 1/2 ≤ ‖z-star (node x y)‖ by linarith) (norm_nonneg (z-node x y))]

end Bloch
end Kitaev
