module

public import Chiral.EchoWindow
public import Chiral.EchoMove

/-!
# Time reversal and the plane limit for both microscopic filters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


open MeasureTheory
variable {L : ℕ} [NeZero L] {g : ℝ}

def chosen (x y : ℝ) (L : ℕ) [NeZero L] := (eigenbasis_exists (static_all x y L)).choose

theorem chosen_diag (x y : ℝ) (L : ℕ) [NeZero L] :
    Diagonalizes (exactH L x y 0) (chosen x y L) :=
  (eigenbasis_exists (static_all x y L)).choose_spec

def slow (x y g : ℝ) (X : Obs L) := Frequency.channel (exactH L x y 0) (chosen x y L) g X
def tilt (x y g : ℝ) (X : Obs L) := Frequency.generator (exactH L x y 0) (chosen x y L) g X

def rolled (x y : ℝ) (A : Family) (u : ℝ) : Family := fun t => evolve (staticAt x y t) u (A t)
def sweptOut (x y : ℝ) (A : Family) (u : ℝ) : Family := fun t => timeAnti (staticAt x y t) (A t) u

theorem Echo.slow_spin (h : Echo A B) (hx : Near x) (hy : Near y) (hg : 0 < g) :
    Echo (fun t => slow x y g (A t)) (fun t => slow x y g (B t)) := by
  have he (X : Family) : (fun t => slow x y g (X t)) = through g (rolled x y X) :=
    funext fun t => channel_time (static_all _ _ _) (chosen_diag _ _ _) hg (X t)
  rw [he,he]
  exact through_echo hg h.left h.right (n := 0) (fun r => (h.move_time hx hy r).seen)
    (fun t => evolve_cont _ _) (fun t => evolve_cont _ _)
    (fun t => time0 (static_all _ _ _) _) (fun t => time0 (static_all _ _ _) _)

theorem Echo.primitive (h : Echo A B) (hx : Near x) (hy : Near y) (u : ℝ) :
    Seen (sweptOut x y A u) (sweptOut x y B (-u)) := by
  obtain ⟨c,hc,ha⟩ := h.left
  obtain ⟨d,hd,hb⟩ := h.right
  have ht (t : View) (hl : 2 ≤ t.side) (r : ℝ) :
      ‖rolled x y A r t‖ ≤ c+d ∧ ‖rolled x y B (-r) t‖ ≤ c+d := by
    rw [rolled,rolled,evolve_norm (static_herm _ _ _ hl),evolve_norm (static_herm _ _ _ hl)]
    exact ⟨(ha _ hl).trans (by linarith),(hb _ hl).trans (by linarith)⟩
  have hp : Seen (fun t => ∫ r in (0:ℝ)..u, rolled x y A r t)
      (fun t => ∫ r in (0:ℝ)..u, rolled x y B (-r) t) := by
    intro X Y F G hF
    exact Seen.interval (P := rolled x y A) (Q := fun r => rolled x y B (-r))
      (fun r => (h.move_time hx hy r).seen) (fun t => evolve_cont _ _)
      (fun t => (evolve_cont (staticAt x y t) (B t)).comp continuous_neg) ht 0 u hF
  have he : sweptOut x y B (-u) = star Complex.I •
      (fun t => ∫ r in (0:ℝ)..u, rolled x y B (-r) t) :=
    funext fun t => anti_reverse _ _ _
  rw [he]
  intro X Y F G hF
  exact Seen.smul hp Complex.I hF

theorem Echo.tilt_spin (h : Echo A B) (hx : Near x) (hy : Near y) (hg : 0 < g) :
    Echo (fun t => tilt x y g (A t)) (fun t => tilt x y g (B t)) := by
  have he (X : Family) : (fun t => tilt x y g (X t)) = through g (sweptOut x y X) :=
    funext fun t => generator_time (static_all _ _ _) (chosen_diag _ _ _) hg (X t)
  rw [he,he]
  exact through_echo hg h.left h.right (n := 1) (fun r => h.primitive hx hy r)
    (fun t => timeAnti_cont _ _) (fun t => timeAnti_cont _ _)
    (fun t => time1 (static_all _ _ _) _) (fun t => time1 (static_all _ _ _) _)

end PlaneSpin
end Kitaev
