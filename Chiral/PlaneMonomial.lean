module

public import Chiral.PlaneRec

/-!
# Vacuum limits for all oriented Clifford monomials
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}

variable {l v w' : List Strip}


theorem short_limit (hx : Near x) (hy : Near y) (hu : 0 < u) (i : Strip)
    (step : ∀ w : List Strip, w.length < n → PhaseLimit (plane x y) (tint w) (fun s => s.expect w))
    (p l : List Strip) (hl : p.length+l.length < n) :
    PhaseLimit (plane x y) (colorSign i.2*tint p*tint l) (fun s => s.shortened u i p l) := by
  induction l generalizing p with
  | nil => simpa [Sample.shortened,Sample.stripOff,mean] using
      PhaseLimit.zero (plane x y) (colorSign i.2*tint p*tint [])
  | cons j l ih =>
    simp_rw [Sample.shortened_cons]
    have hf : PhaseLimit (plane x y) (parity i j) (fun s => s.factor u i j) :=
      (cut_limit hx hy hu i j).scale (by simp [mul_comm])
    rw [List.length_cons] at hl
    apply PhaseLimit.add
    · apply hf.mul (step (p++l) (by rw [List.length_append]; omega))
      rw [parity,tint_cons,tint_append]; ring
    have hs := (ih (p++[j]) (by simp; omega)).neg
    rw [show colorSign i.2*tint p*tint (j::l) = colorSign i.2*tint (p++[j])*tint l by
      rw [tint_cons,tint_append,tint_cons,show tint [] = 1 by rfl]; ring]
    exact hs

theorem mon_limit (hx : Near x) (hy : Near y) (l : List Strip) :
    PhaseLimit (plane x y) (tint l) (fun s => s.expect l) := by
  induction l using (measure (fun l : List Strip => l.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil =>
      apply (PhaseLimit.constant (z := 1) (by simp [tint])).same
      exact Eventually.of_forall fun s => (mean_one s.plusR).symm
    | cons i l =>
      apply PhaseLimit.approx
      intro ε he
      let u := min 1 (ε/3000000)
      have hu : 0 < u := by unfold u; positivity
      have hh := short_limit hx hy hu i (n := (i::l).length) ih [] l (by simp)
      rw [show tint [] = 1 from rfl,mul_one,← tint_cons] at hh
      refine ⟨_,hh,?_⟩
      filter_upwards [plane_width hu] with s hs
      apply (s.shortened_close hx hy hu (min_le_left _ _) hs i l).trans
      unfold Shell.amplitude u
      linarith only [min_le_right (1:ℝ) (ε/3000000)]

end PlaneSpin
end Kitaev
