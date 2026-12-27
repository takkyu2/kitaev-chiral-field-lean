module

public import Chiral.ColumnCAR

/-!
# Exact integer Gram calculations in a possibly degenerate spin vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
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

variable {ch : Bool → Chain}

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

variable {X Y B : Op d}

omit [DecidableEq d] in
theorem gr_right (he : X * R = Y * R) (B Z : Op d) : gram R B Z X = gram R B Z Y := by
  rw [gram,gram,mean_comm R,mean_comm R,mean,mean,mul_assoc _ X R,mul_assoc _ Y R,he]

omit [DecidableEq d] in
theorem gr_left (hr : State R) (hb : star B = B) (he : X * R = Y * R) (Z : Op d) :
    gram R B X Z = gram R B Y Z := by
  rw [gram_symm hr hb X,gram_symm hr hb Y,gr_right he]

omit [DecidableEq d] in
theorem gr_both (hr : State R) (hb : star B = B) (he : X * R = Y * R) :
    gram R B X X = gram R B Y Y := by rw [gr_left hr hb he,gr_right he]

theorem gr_adj (R D X Y : Op d) :
    gram R 1 (D * X) Y = gram R 1 X (star D * Y) := by
  rw [gram,gram,mul_one,mul_one,star_mul,mul_assoc]

theorem gr_perp (h : Moving ch T R P D) (hi : i < 30) (hx : valid (i+1) x = true) (Z : Op d) :
    gram R 1 (D i * Z) (realize D x) = 0 := by
  have he : star (D i) * realize D x * R = (0:Op d) * R := by
    rw [mul_assoc,erase_before h (Nat.lt_succ_self i) hi hx,zero_mul]
  rw [gr_adj,gr_right he]
  simp [gram,mean]

theorem gr_same (h : Moving ch T R P D) (hi : i < 30) (hx : valid (i+1) x = true) (Z : Op d) :
    gram R 1 (D i * Z) (D i * realize D x) = gram R 1 Z (realize D x) := by
  rw [gr_adj]
  apply gr_right
  rw [mul_assoc,mul_assoc,erase_first h hi hx]

theorem gr_square (hr : State R) (h : Moving ch T R P D) (hx : valid n x = true) :
    gram R 1 (realize D x) (realize D x) = (square x:ℝ) := by
  induction x generalizing n with
  | v a => simp [realize,gram_real,gram_real',square,show gram R 1 1 1 = 1 by simp [gram,mean_one hr]]
  | br i l r il ir =>
    rw [good_br] at hx
    rw [realize,gram_add,gram_add',gram_add',gram_symm hr (star_one (Op d)) (realize D l) (D i * _),
      gr_perp h hx.2.1 hx.2.2.1,gr_same h hx.2.1 hx.2.2.2,il hx.2.2.1,ir hx.2.2.2,
      add_zero,zero_add,square,Int.cast_add]

theorem gr_twice (hr : State R) (h : Moving ch T R P D)
    (hx : valid n x = true) (hy : valid n y = true) :
    2 * gram R 1 (realize D x) (realize D y) = (twice x y:ℝ) := by
  have he := gr_square hr h (good_plus hx hy)
  rw [realize_plus,gram_add,gram_add',gram_add',gr_square hr h hx,gr_square hr h hy,
    gram_symm hr (star_one (Op d)) (realize D y) (realize D x)] at he
  rw [twice,Int.cast_sub,Int.cast_sub]
  linarith

theorem gr_head (hr : State R) (h : Moving ch T R P D) (hx : valid n x = true) :
    gram R 1 1 (realize D x) = (emptyKey x:ℝ) := by
  induction x generalizing n with
  | v a => rw [realize,gram_real',emptyKey,show gram R 1 1 1 = 1 by simp [gram,mean_one hr],mul_one]
  | br i l r il _ =>
    rw [good_br] at hx
    have he : star (D i) * (1:Op d) * R = (0:Op d)*R := by rw [mul_one,h.vacuum,zero_mul]
    rw [realize,gram_add',il hx.2.2.1,gram_symm hr (star_one (Op d)) 1 (D i * _),gr_adj,
      gr_right he,emptyKey]
    simp [gram,mean]

end Col

end Bath

end Defect
end Kitaev
