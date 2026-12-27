module

public import Chiral.ColumnStrict
public import Chiral.ColumnMap

/-!
# Bounds for column operators and their commutators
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

variable {ch : Bool → Chain}

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

theorem mass_nonneg (x : Col) : 0 ≤ (mass₁ x:ℝ) := by
  induction x with
  | v a => rw [mass₁,Int.cast_abs]; positivity
  | br i l r il ir => rw [mass₁,Int.cast_add]; exact add_nonneg il ir

theorem work_nonneg (x : Col) : 0 ≤ (work x:ℝ) := by
  induction x with
  | v a => simp [work]
  | br i l r il ir =>
    rw [work,Int.cast_add,Int.cast_add]
    exact add_nonneg (add_nonneg il ir) (mass_nonneg r)

theorem mul_small {X Y : Op d} {u v : ℝ} (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ v) :
    ‖X*Y‖ ≤ u*v :=
  (norm_mul_le X Y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem mul_unit {X Y : Op d} {v : ℝ} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ v) :
    ‖X*Y‖ ≤ v := (mul_small hx hy).trans_eq (one_mul _)

theorem column_norm [Nonempty d] (h : Moving ch T R P D) (hx : valid n x = true) :
    ‖realize D x‖ ≤ (mass₁ x:ℝ) := by
  induction x generalizing n with
  | v a => rw [realize,mass₁,norm_smul,norm_one,mul_one,Real.norm_eq_abs,Int.cast_abs]
  | br i l r il ir =>
    rw [good_br] at hx
    rw [realize,mass₁,Int.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (il hx.2.2.1)
      (mul_unit (h.norm _ hx.2.1) (ir hx.2.2.2)))

theorem action_real (T X : Op d) (u : ℝ) :
    action T (u • X) = u • action T X := by
  simp only [← Complex.coe_smul,map_smul]

theorem column_rate [Nonempty d] (h : Moving ch T R P D) (hx : valid n x = true) :
    ‖action T (realize D x)‖ ≤ 6 * (work x:ℝ) := by
  induction x generalizing n with
  | v a => simp [realize,work,action_one]
  | br i l r il ir =>
    rw [good_br] at hx
    rw [realize,map_add,action_mul,work,Int.cast_add,Int.cast_add]
    have ht := mul_small (h.rate _ hx.2.1) (column_norm h hx.2.2.2)
    have hr := mul_unit (h.norm _ hx.2.1) (ir hx.2.2.2)
    exact (norm_add_le _ _).trans ((add_le_add (il hx.2.2.1)
      ((norm_add_le _ _).trans (add_le_add ht hr))).trans_eq (by ring))

end Col

end Bath

end Defect
end Kitaev
