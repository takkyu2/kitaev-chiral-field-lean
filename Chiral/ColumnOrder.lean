module

public import Chiral.Column

/-!
# Ordering invariants for sparse column addition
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

@[simp] theorem good_v (n : ℕ) (a : ℤ) : valid n (v a) = true := rfl

theorem good_br : valid n (br i x y) = true ↔
    n ≤ i ∧ i < 30 ∧ valid (i+1) x = true ∧ valid (i+1) y = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem good_mono {m : ℕ} (h : valid n x = true) (hle : m ≤ n) : valid m x = true := by
  cases x with
  | v _ => rfl
  | br i l r =>
    rw [good_br] at h ⊢
    exact ⟨hle.trans h.1,h.2⟩

theorem good_times (a : ℤ) (h : valid n x = true) : valid n (times a x) = true := by
  induction x generalizing n with
  | v _ => rfl
  | br i l r il ir =>
    rw [good_br] at h
    exact good_br.mpr ⟨h.1,h.2.1,il h.2.2.1,ir h.2.2.2⟩

theorem good_head (a : ℤ) (h : valid n x = true) : valid n (addHead a x) = true := by
  induction x generalizing n with
  | v _ => rfl
  | br i l r il _ =>
    rw [good_br] at h
    exact good_br.mpr ⟨h.1,h.2.1,il h.2.2.1,h.2.2.2⟩

theorem good_insert {r : Col} {u w : Col → Col} (hi : i < 30)
    (hr : valid (i+1) r = true)
    (hu : ∀ x, valid (i+1) x = true → valid (i+1) (u x) = true)
    (hw : ∀ x, valid (i+1) x = true → valid (i+1) (w x) = true)
    (hn : n ≤ i) (hx : valid n x = true) : valid n (insertAt i r u w x) = true := by
  induction x generalizing n with
  | v a => exact good_br.mpr ⟨hn,hi,hu _ rfl,hr⟩
  | br j s t il _ =>
    rw [good_br] at hx
    rw [insertAt]
    split
    next hij => exact good_br.mpr ⟨hn,hi,hu _ (good_br.mpr ⟨hij,hx.2⟩),hr⟩
    split
    next hij =>
      subst j
      exact good_br.mpr ⟨hn,hi,hu _ hx.2.2.1,hw _ hx.2.2.2⟩
    exact good_br.mpr ⟨hx.1,hx.2.1,il (by omega) hx.2.2.1,hx.2.2.2⟩

theorem good_plus (hx : valid n x = true) (hy : valid n y = true) :
    valid n (plus x y) = true := by
  induction x generalizing n y with
  | v a => exact good_head a hy
  | br i l r il ir =>
    rw [good_br] at hx
    exact good_insert hx.2.1 hx.2.2.2 (fun _ => il hx.2.2.1)
      (fun _ => ir hx.2.2.2) hx.1 hy

end Col

end Bath

end Defect
end Kitaev
