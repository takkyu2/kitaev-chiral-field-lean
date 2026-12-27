module

public import Chiral.ExteriorGauge

/-!
# A sector stabilizer has one common Majorana sign on every interior pin
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

theorem line_rad (p q : Cell L) (a : Bool) (n : ℕ) :
    rad p (q+lineCell L a n) ≤ rad p q + n := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [he]
  | succ n ih =>
    rw [line_succ,← add_assoc]
    exact (rad_triangle _ (q+lineCell L a n) _).trans ((Nat.add_le_add ih (rad_step _ _)).trans_eq (by omega))

theorem line_sign {f : Cell L → ℂ}
    (h : ∀ q a, rad p q + 1 ≤ r → f q = f (q+step a))
    (a : Bool) (hn : rad p q + n ≤ r) : f q = f (q+lineCell L a n) := by
  induction n with
  | zero =>
    have he : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    simp [he]
  | succ n ih =>
    rw [line_succ,← add_assoc]
    exact (ih (by omega)).trans (h _ a (by have := line_rad p q a n; omega))

theorem common_sign {f : Cell L → ℂ}
    (h : ∀ q a, rad p q + 1 ≤ r → f q = f (q+step a))
    (hq : 2*rad p q ≤ r) : f q = f p := by
  let u := (q.1,p.2)
  have hu : rad p u ≤ rad p q := by simp [u,rad,ringDist]
  have ha : f u = f p := by
    have hm : ringDist p.1 q.1 ≤ rad p q := le_max_left _ _
    unfold ringDist at hm
    rcases min_le_iff.mp hm with hn|hn
    · have he := line_sign h (q := u) (n := (p.1-q.1).val) false (by omega)
      simpa [lineCell,u] using he
    have he := line_sign h (q := p) (n := (q.1-p.1).val) false (by simp; omega)
    obtain ⟨x,y⟩ := p
    simpa [lineCell,u] using he.symm
  refine Eq.trans ?_ ha
  have hm : ringDist p.2 q.2 ≤ rad p q := le_max_right _ _
  unfold ringDist at hm
  rcases min_le_iff.mp hm with hn|hn
  · have he := line_sign h (q := q) (n := (p.2-q.2).val) true (by omega)
    obtain ⟨x,y⟩ := q
    simpa [lineCell,u] using he
  have he := line_sign h (q := u) (n := (q.2-p.2).val) true (by omega)
  simpa [lineCell,u] using he.symm

theorem stable_sign (h : Away p r T) (hk : h.change k = k) (i : Pin L)
    (hi : 2*rad p (Patch.cell i) ≤ r) : sign₂ (h.parityAt i) = sign₂ (h.phase p) := by
  rw [h.parity_inside i (by omega)]
  refine common_sign (f := fun u => sign₂ (h.phase u)) (fun q a hq => ?_) hi
  have he := h.changed k (q,a)
  rw [hk,Away.delta] at he
  dsimp only at he
  rw [sign₂_add,sign₂_add,h.edge_fix a hq,mul_one] at he
  have hs : sg (k (q,a)) ≠ 0 := by cases k (q,a) <;> simp [sg]
  have hu := mul_left_cancel₀ hs ((mul_one _).trans he)
  have hv := congrArg (sign₂ (h.phase q) * ·) hu
  rw [mul_one,← mul_assoc,sign₂_sq,one_mul] at hv
  exact hv

end Soft
end Kitaev
