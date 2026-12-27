module

public import Chiral.Price

/-!
# Gram bounds for trial columns without a finite-section assumption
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

variable {r s u : ℝ}

theorem gram_prod_bound (hr : State R) (ha : ‖A‖ ≤ u)
    (hx : gram R 1 X X ≤ r^2) : gram R 1 (A*X) (A*X) ≤ (u*r)^2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [sq,← CStarRing.norm_star_mul_self,CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one] at he
  have hb := re_mean_mono hr (dress_mono (star X) he)
  rw [dress,dress,star_star,Matrix.mul_smul,Matrix.smul_mul,← Complex.coe_smul,mean_smul,
    Complex.re_ofReal_mul,← mul_assoc,← star_mul,mul_assoc (star (A * X))] at hb
  rw [gram,mul_one,mul_pow]
  exact hb.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))

theorem gram_unit_bound (hr : State R) (ha : ‖A‖ ≤ u) : gram R 1 A A ≤ u^2 := by
  simpa only [mul_one] using gram_prod_bound hr ha
    (show gram R 1 1 1 ≤ (1:ℝ)^2 by simp [gram,mean_one hr])

theorem gram_triangle (hr : State R) (hb : 0 ≤ B) (hr' : 0 ≤ r) (hs : 0 ≤ s)
    (hx : gram R B X X ≤ r^2) (hy : gram R B Y Y ≤ s^2) :
    gram R B (X+Y) (X+Y) ≤ (r+s)^2 := by
  rw [gram_add,gram_add',gram_add']
  linarith only [hx,hy,(abs_le.mp (gram_abs hr hb hx hy hr' hs)).2,
    (abs_le.mp (gram_abs hr hb hy hx hs hr')).2]

omit [DecidableEq d] in
theorem gram_neg (R B X : Op d) : gram R B (-X) (-X) = gram R B X X := by
  rw [gram,gram,star_neg,neg_mul,neg_mul,mul_neg,neg_neg]

omit [DecidableEq d] in
theorem gram_op_add (R B C X Y : Op d) :
    gram R (B+C) X Y = gram R B X Y + gram R C X Y := by
  rw [gram,gram,gram,mul_add,add_mul,mean_add,Complex.add_re]

theorem gram_move (R B X Y : Op d) : gram R B X Y = gram R 1 X (B*Y) := by
  rw [gram,gram,mul_one,mul_assoc]

theorem gram_reflect (ha : Reflection A) (R X : Op d) :
    gram R 1 (A*X) (A*X) = gram R 1 X X := by
  rw [gram,gram,mul_one,mul_one,star_mul,show star A = A from ha.herm,mul_assoc,← mul_assoc A,ha.sq,one_mul]

theorem gram_residual [Nonempty d] (hr : State R) (hh : ∀ b, star (L b) = L b)
    (h : EdgeClifford L) (hr' : 0 ≤ r) (hs : 0 ≤ s)
    (hx : gram R 1 X X ≤ r^2) (hz : gram R 1 (price T L a * X) (price T L a * X) ≤ s^2) :
    gram R (metric T L) X X ≤ r*s + 11/4*r^2 := by
  have hn : ‖difference L a‖ ≤ 7/4 :=
    le_of_sq_le_sq (by rw [difference_norm hh h]; norm_num) (by norm_num)
  have hv := (abs_le.mp (gram_abs hr zero_le_one hx (gram_prod_bound hr hn hx) hr'
    (by positivity))).2
  have ht := (abs_le.mp (gram_abs hr zero_le_one hx hz hr' hs)).2
  rw [metric_decompose T L a,gram_op_add,gram_op_add,gram_move R (price _ _ _),
    gram_move R (difference _ _)]
  linarith only [hx,hv,ht]

end Wick
end Kitaev
