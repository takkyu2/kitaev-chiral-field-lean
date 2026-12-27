module

public import Chiral.DuoMotion

/-!
# Generator transfer at a fixed nonzero filter scale
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}

open MeasureTheory

theorem Compatible.antiderivative (h : Compatible G) (hc : Actions G a)
    (ha : Matches A) (u : ℝ) :
    Matches (d := d) (fun n z => timeAnti (total G n z) (A n z) u) := by
  obtain ⟨c,_,hb⟩ := ha.bound
  have ht (n z) (t : ℝ) : ‖evolve (total G n z) t (A n z)‖ ≤ c := by
    rw [evolve_norm (hc.herm _ _)]
    exact hb _ _
  exact (interval_match (P := fun r n z => evolve (total G n z) r (A n z))
    (h.motion hc ha) (fun n z => evolve_cont _ _) ht 0 u).smul Complex.I

abbrev Bases (d : Duo) := (n : ℕ) → (z : Bool) → Frame (Space (d.t n z).side)

theorem Compatible.filtered (h : Compatible G) (hc : Actions G a) (ha : Matches A)
    {D : Bases d} (hd : ∀ n z, Diagonalizes (total G n z) (D n z)) (hg : 0 < g) :
    Matches (d := d) (fun n z => generator (total G n z) (D n z) g (A n z)) := by
  let P (u : ℝ) : Items d := fun n z => windowed g (timeAnti (total G n z) (A n z)) u
  have he : (fun n z => generator (total G n z) (D n z) g (A n z)) =
      (fun n z => ∫ u, P u n z) := funext fun n => funext fun z =>
    generator_time (hc.herm n z) (hd n z) hg _
  rw [he]
  obtain ⟨c,_,hb⟩ := ha.bound
  have ht (n z) : Integrable (fun u => P u n z) :=
    window_int hg (timeAnti_cont _ _) (time1 (hc.herm n z) (A n z))
  apply integral_match (P := P)
    (fun u => (h.antiderivative hc ha _).smul (wave u)) ht
    ((wave.integrable_pow_mul volume 1).mul_const (c * timeScale g ^ 1))
  intro n z u
  exact window_le hg (F := timeAnti (total G n z) (A n z)) (C := c) (n := 1)
    (fun t => (time1 (hc.herm n z) _ t).trans
      (mul_le_mul_of_nonneg_right (hb n z) (by positivity))) u

end SpinLimit
end Kitaev
