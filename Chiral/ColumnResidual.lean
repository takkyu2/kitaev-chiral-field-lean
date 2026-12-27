module

public import Chiral.ColumnKet

/-!
# Spin-vacuum bounds for the exact integer residuals
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}


theorem good_vac : valid 0 vac = true := rfl

theorem total_upper (h : Frame T R P D) :
    realize D (times base (upper vac)) * R = (total:ℝ) • (star (port D) * R) := by
  rw [realize_times,Matrix.smul_mul,upper_eq h good_vac,← scale_ket,ket_vac,
    Matrix.smul_mul,one_mul,Matrix.mul_smul,smul_smul,smul_smul,total_eq,sq,mul_assoc]

theorem total_vac (D : Ladder d) :
    realize D (times (base^2) vac) * R = (total:ℝ) • ((1:Op d) * R) := by
  rw [realize_times,Int.cast_pow,← scale_ket,ket_vac,smul_smul,total_eq,Matrix.smul_mul]

theorem total_both (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (times (4*base) (both x)) * R =
      (total:ℝ) • ((4:ℝ) • (center D * ket D x) * R) := by
  rw [realize_times,Matrix.smul_mul,both_eq h hx,← scale_ket,Matrix.smul_mul,Matrix.mul_smul,
    Int.cast_mul,Int.cast_ofNat,total_eq,Matrix.smul_mul,mul_assoc]
  module

theorem diffW_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (diffW x) * R = (total:ℝ) • (resX D x * R) := by
  rw [diffW,realize_plus,add_mul,total_upper h,realize_times,Matrix.smul_mul,pay_eq h hx,
    Int.cast_neg,Int.cast_one,neg_smul,one_smul,resX,sub_mul,smul_sub,sub_eq_add_neg]

theorem diffZ_eq (h : Frame T R P D) (hx : valid 0 x = true) (hy : valid 0 y = true) :
    realize D (diffZ x y) * R = (total:ℝ) • (resY D x y * R) := by
  have hh : realize D (times (-1) (payment y)) * R = -((total:ℝ) • (power D y * R)) := by
    rw [realize_times,Matrix.smul_mul,pay_eq h hy,Int.cast_neg,Int.cast_one,neg_smul,one_smul]
  rw [diffZ,realize_plus,realize_plus,add_mul,add_mul,total_vac,total_both h hx,hh,
    resY,sub_mul,add_mul,smul_sub,smul_add,sub_eq_add_neg,add_assoc]

theorem gr_res (hr : State R) (h : Frame T R P D) {X : Op d} (hx : valid 0 x = true)
    (he : realize D x * R = (total:ℝ) • (X * R)) :
    (total:ℝ)^2 * gram R 1 X X = (square x:ℝ) := by
  rw [← Matrix.smul_mul] at he
  rw [← gr_square hr h hx,gr_both hr (star_one _) he,gram_real,gram_real',sq,mul_assoc]

theorem resX_bound (hr : State R) (h : Frame T R P D) (hx : valid 0 x = true)
    (hs : strict x = true) (hk : okW x = true) :
    gram R 1 (resX D x) (resX D x) ≤ (325 / 10^5)^2 := by
  have hv : valid 0 (diffW x) = true :=
    good_plus (good_times _ (good_upper good_vac)) (good_times _ (good_payment hx hs))
  have hg := gr_res hr h hv (diffW_eq h hx)
  have hh : (10:ℝ)^10 * (square (diffW x):ℝ) ≤ 325^2 * (total:ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true hk)
  rw [← hg] at hh
  apply le_of_mul_le_mul_left _ (pow_pos total_pos 2)
  linarith

theorem resY_bound (hr : State R) (h : Frame T R P D) (hx : valid 0 x = true)
    (hy : valid 0 y = true) (hs : strict y = true) (hk : okZ x y = true) :
    gram R 1 (resY D x y) (resY D x y) ≤ (275 / 10^4)^2 := by
  have hv : valid 0 (diffZ x y) = true :=
    good_plus (good_times _ good_vac)
      (good_plus (good_times _ (good_both hx)) (good_times _ (good_payment hy hs)))
  have hg := gr_res hr h hv (diffZ_eq h hx hy)
  have hh : (10:ℝ)^8 * (square (diffZ x y):ℝ) ≤ 275^2 * (total:ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true hk)
  rw [← hg] at hh
  apply le_of_mul_le_mul_left _ (pow_pos total_pos 2)
  linarith

end Col

end Bath

end Defect
end Kitaev
