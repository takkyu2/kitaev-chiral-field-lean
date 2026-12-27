module

public import Chiral.Mass

/-!
# Exact isotropic minimum at the two Dirac nodes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real


variable {z w : ℂ} {κ : ℝ}

theorem near_one : Near 1 := by constructor <;> norm_num

theorem unit_coords (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa [Complex.normSq_apply,sq] using
    (Complex.normSq_eq_norm_sq z).trans (by rw [hz,one_pow])

theorem S_chords (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    S z w ^ 2 = 2*(1-z.re)*(1-w.re)*(1-(w*star z).re) := by
  simp only [S,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  linear_combination (1-w.re)^2 * unit_coords hz + (1-z.re)^2 * unit_coords hw

theorem iso_sum (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (z.re+1/2)+(w.re+1/2)+((w*star z).re+1/2) = ‖f 1 1 z w‖^2/2 := by
  simp only [f,Complex.ofReal_one,one_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.one_im,Complex.one_re]
  linear_combination -1/2 * unit_coords hz - 1/2 * unit_coords hw

theorem iso_coord (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |z.re+1/2| ≤ 3 * ‖f 1 1 z w‖ := by
  have hh := center_estimate near_one near_one hz hw
  rw [show center 1 1 = -(1/2) by unfold center; norm_num,sub_neg_eq_add] at hh
  linarith [norm_nonneg (f 1 1 z w)]

theorem three_coords {a b c t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4)
    (ha : |a| ≤ 3*t) (hb : |b| ≤ 3*t) (hc : |c| ≤ 2) (hs : a+b+c = t^2/2) :
    27/4 - 2*(3/2-a)*(3/2-b)*(3/2-c) ≤ 216*t^2 := by
  have hc' : |c| ≤ 8*t := by
    rw [abs_le] at *
    constructor <;> nlinarith only [ht,ht',ha.1,ha.2,hb.1,hb.2,hs]
  have prod {a b b' : ℝ} (ha : |a| ≤ 3*t) (hb : |b| ≤ b') :
      |a*b| ≤ 3*t*b' := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have hab := prod ha hb
  have hac := prod ha hc'
  have hbc := prod hb hc'
  have h := mul_le_mul hab hc (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h
  linarith only [(abs_le.mp hab).1,(abs_le.mp hac).1,(abs_le.mp hbc).1,
    (abs_le.mp h).2,hs,sq_nonneg t]

theorem iso_defect (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    27/4 - S z w ^ 2 ≤ 216 * ‖f 1 1 z w‖^2 := by
  have hb := iso_coord hw hz
  rw [f_flip] at hb
  have hc := Complex.abs_re_le_norm (w*star z)
  rw [norm_mul,norm_star,hz,hw,one_mul] at hc
  have h := three_coords (norm_nonneg _) (f_bound near_one near_one hz hw)
    (iso_coord hz hw) hb (c := (w*star z).re+1/2)
    (by rw [abs_le] at *; constructor <;> linarith) (iso_sum hz hw)
  rw [S_chords hz hw]
  linarith only [h]

theorem strength_iso : strength 1 1 = 3*√3/2 := by
  have hs := height_sq near_one near_one
  rw [show center 1 1 = -(1/2) by norm_num [center]] at hs
  have he : height 1 1 = √3/2 := by
    nlinarith only [hs,height_lower near_one near_one,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  rw [strength,he]
  norm_num [weight]
  ring

theorem iso_edge (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hk : |κ| ≤ 1/32) :
    6 * √3 * |κ| ≤ 2 * delta 1 1 κ z w := by
  have h := iso_defect hz hw
  have he : 864*κ^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hh
    linarith only [hh]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by have := delta_nn 1 1 κ z w; positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),sq_abs,mul_pow,delta_sq]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg κ),
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖f 1 1 z w‖)]

theorem gap_iso (hk : |κ| ≤ 1/32) : bulkGap 1 1 κ = 6 * √3 * |κ| := by
  apply le_antisymm
  · refine (gap_upper near_one near_one κ).trans (le_of_eq ?_)
    rw [leading,strength_iso]
    ring
  refine le_csInf ⟨_,posNode 1 1,posNode_mem near_one near_one,rfl⟩ ?_
  rintro _ ⟨p,hp,rfl⟩
  exact iso_edge hp.1 hp.2 hk

end Bloch
end Kitaev
