module

public import Chiral.Column

/-!
# Realization of integer columns by spin operators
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

def realize (D : Ladder d) : Col → Op d
  | v a => (a:ℝ) • (1:Op d)
  | br i l r => realize D l + D i * realize D r

theorem leaf_zero (D : Ladder d) : realize D (v 0) = 0 := by simp [realize]

theorem realize_times (D : Ladder d) (a : ℤ) (x : Col) :
    realize D (times a x) = (a:ℝ) • realize D x := by
  induction x with
  | v b => rw [times,realize,realize,Int.cast_mul,smul_smul]
  | br i l r il ir => rw [times,realize,realize,il,ir,smul_add,Matrix.mul_smul]

theorem realize_head (D : Ladder d) (a : ℤ) (x : Col) :
    realize D (addHead a x) = (a:ℝ) • (1:Op d) + realize D x := by
  induction x with
  | v b => rw [addHead,realize,realize,Int.cast_add,add_smul]
  | br i l r il _ => rw [addHead,realize,realize,il,add_assoc]

theorem realize_insert (D : Ladder d) {i : ℕ} {l r : Col} {u w : Col → Col}
    (hu : ∀ x, realize D (u x) = realize D l + realize D x)
    (hw : ∀ x, realize D (w x) = realize D r + realize D x) (x : Col) :
    realize D (insertAt i r u w x) = realize D (br i l r) + realize D x := by
  induction x with
  | v a => simp only [insertAt,realize,hu]; abel
  | br j s t il _ =>
    rw [insertAt]
    split
    · rw [realize,realize,hu]; abel
    split
    next hij =>
      subst j
      rw [realize,realize,realize,hu,hw,mul_add]
      abel
    rw [realize,il]
    simp only [realize,add_assoc]

theorem realize_plus (D : Ladder d) (x y : Col) :
    realize D (plus x y) = realize D x + realize D y := by
  induction x generalizing y with
  | v a => exact realize_head D a y
  | br i l r il ir => exact realize_insert D il ir y

theorem in_sector (h : Moving ch T R P D) (x : Col) : Commute (realize D x) P := by
  induction x with
  | v a => exact (Commute.one_left P).smul_left (a:ℝ)
  | br i l r il ir => exact il.add_left ((h.sector i).mul_left ir)

end Col

end Bath

end Defect
end Kitaev
