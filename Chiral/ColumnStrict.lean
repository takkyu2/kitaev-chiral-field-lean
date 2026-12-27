module

public import Chiral.ColumnOrder

/-!
# Creation, annihilation and one leakage step preserve validity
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

theorem good_push (hn : n ≤ i) (hi : i < 30) (h : valid n x = true) :
    valid n (push i x) = true := by
  induction x generalizing n with
  | v a => exact good_br.mpr ⟨hn,hi,rfl,rfl⟩
  | br j l r il ir =>
    rw [good_br] at h
    rw [push]
    split
    next hij => exact good_br.mpr ⟨hn,hi,rfl,good_br.mpr ⟨hij,h.2⟩⟩
    split
    next hij => subst j; exact good_br.mpr ⟨hn,hi,rfl,h.2.2.1⟩
    exact good_br.mpr ⟨h.1,h.2.1,il (by omega) h.2.2.1,good_times _ (ir (by omega) h.2.2.2)⟩

theorem good_pull (h : valid n x = true) (i : ℕ) : valid n (pull i x) = true := by
  induction x generalizing n with
  | v a => rfl
  | br j l r il ir =>
    rw [good_br] at h
    rw [pull]
    split
    · rfl
    split
    · exact good_mono h.2.2.2 (by omega)
    exact good_br.mpr ⟨h.1,h.2.1,il h.2.2.1,good_times _ (ir h.2.2.2)⟩

theorem good_shift (ch : Bool → Chain) (hn : n ≤ i) (hi : interior i = true) (h : valid (i+1) x = true) :
    valid (n-1) (shift ch i x) = true := by
  simp only [interior,decide_eq_true_eq] at hi
  have hh := good_mono h (show n-1 ≤ i+1 by omega)
  exact good_plus (good_times _ (good_push (by omega) (by omega) hh))
    (good_plus (good_times _ (good_push (by omega) (by omega) hh))
      (good_times _ (good_push (by omega) (by omega) hh)))

theorem strict_br : strict (br i x y) = true ↔
    interior i = true ∧ strict x = true ∧ strict y = true := by
  simp only [strict,Bool.and_eq_true,and_assoc]

theorem good_motion (ch : Bool → Chain) (h : valid n x = true) (hs : strict x = true) : valid (n-1) (motion ch x) = true := by
  induction x generalizing n with
  | v a => rfl
  | br i l r il ir =>
    rw [good_br] at h
    rw [strict_br] at hs
    have hl := good_mono (il h.2.2.1 hs.2.1) (show n-1 ≤ i+1-1 by omega)
    have hr := good_mono (ir h.2.2.2 hs.2.2) (show n-1 ≤ i+1-1 by omega)
    exact good_plus hl (good_plus (good_shift ch h.1 hs.1 h.2.2.2)
      (good_push (by omega) h.2.1 hr))

theorem good_flow (h : valid n x = true) (hs : strict x = true) : valid (n-1) (flow x) = true :=
  good_motion chain h hs

theorem good_lower (h : valid 0 x = true) : valid 0 (lower x) = true :=
  good_plus (good_times _ (good_pull h 0)) (good_times _ (good_push (by decide) (by decide) h))

theorem good_upper (h : valid 0 x = true) : valid 0 (upper x) = true :=
  good_plus (good_times _ (good_push (by decide) (by decide) h)) (good_times _ (good_pull h 15))

theorem good_both (h : valid 0 x = true) : valid 0 (both x) = true :=
  good_plus (good_lower h) (good_upper h)

end Col

end Bath

end Defect
end Kitaev
