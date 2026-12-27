module

public import Chiral.WickRatio

/-!
# Real Gram inequalities in arbitrary mixed spin states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

def gram (R B X Y : Op d) := (mean R (star X * B * Y)).re

omit [DecidableEq d] in
theorem gram_add (R B X Y Z : Op d) : gram R B (X+Y) Z = gram R B X Z + gram R B Y Z := by
  rw [gram,gram,gram,star_add,add_mul,add_mul,mean_add,Complex.add_re]

omit [DecidableEq d] in
theorem gram_add' (R B X Y Z : Op d) : gram R B Z (X+Y) = gram R B Z X + gram R B Z Y := by
  rw [gram,gram,gram,mul_add,mean_add,Complex.add_re]

omit [DecidableEq d] in
theorem gram_sub (R B X Y Z : Op d) : gram R B (X-Y) Z = gram R B X Z - gram R B Y Z := by
  rw [gram,gram,gram,star_sub,sub_mul,sub_mul,mean_sub,Complex.sub_re]

omit [DecidableEq d] in
theorem gram_sub' (R B X Y Z : Op d) : gram R B Z (X-Y) = gram R B Z X - gram R B Z Y := by
  rw [gram,gram,gram,mul_sub,mean_sub,Complex.sub_re]

omit [DecidableEq d] in
theorem gram_real (R B X Y : Op d) (t : ℝ) : gram R B (t • X) Y = t * gram R B X Y := by
  rw [gram,gram,star_smul,star_trivial t,Matrix.smul_mul,Matrix.smul_mul,
    ← Complex.coe_smul,mean_smul,Complex.re_ofReal_mul]

omit [DecidableEq d] in
theorem gram_real' (R B X Y : Op d) (t : ℝ) : gram R B Y (t • X) = t * gram R B Y X := by
  rw [gram,gram,Matrix.mul_smul,← Complex.coe_smul,mean_smul,Complex.re_ofReal_mul]

omit [DecidableEq d] in
theorem gram_symm (hr : State R) (hb : star B = B) (X Y : Op d) :
    gram R B X Y = gram R B Y X := by
  have he := congrArg Complex.re (mean_star hr (star X * B * Y))
  rw [star_mul,star_mul,hb,star_star,← mul_assoc,Complex.star_def,Complex.conj_re] at he
  exact he.symm

theorem gram_nn (hr : State R) (hb : 0 ≤ B) (X : Op d) : 0 ≤ gram R B X X := by
  have hh := re_mean_mono hr (nonneg_iff_posSemidef.mpr (hb.posSemidef.conjTranspose_mul_mul_same X))
  simpa [gram,mean,star_eq_conjTranspose] using hh

theorem gram_cs (hr : State R) (hb : 0 ≤ B) (X Y : Op d) :
    gram R B X Y ^ 2 ≤ gram R B X X * gram R B Y Y := by
  have hh (t : ℝ) : 0 ≤ gram R B X X * (t*t) + (2 * gram R B X Y)*t + gram R B Y Y := by
    have he := gram_nn hr hb (t • X + Y)
    simp only [gram_add,gram_add',gram_real,gram_real'] at he
    rw [gram_symm hr (show star B = B from hb.isSelfAdjoint) Y X] at he
    linarith
  have hh' := discrim_le_zero hh
  unfold discrim at hh'
  linarith

theorem gram_abs (hr : State R) (hb : 0 ≤ B) {r s : ℝ} (hx : gram R B X X ≤ r^2)
    (hy : gram R B Y Y ≤ s^2) (hr' : 0 ≤ r) (hs' : 0 ≤ s) : |gram R B X Y| ≤ r*s := by
  have hh := (gram_cs hr hb X Y).trans (mul_le_mul hx hy (gram_nn hr hb _) (sq_nonneg _))
  rw [← mul_pow,← sq_abs] at hh
  exact le_of_sq_le_sq hh (by positivity)

end Wick
end Kitaev
