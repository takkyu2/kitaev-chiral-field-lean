module

public import Chiral.PlaneView
public import Chiral.RailBond
public import Chiral.SpinFibre

/-!
# Removing twists along signed integer displacements from a marked cell
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana FluxBound Paths Wick Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}


def delta (L : ℕ) (r : Tile) : Cell L := (r.1,r.2)
def theta (z w : ℂ) (r : Tile) := z^r.1*w^r.2
def thread (g : Gauge L) (c : Cell L) (r : Tile) :=
  gaugePhase g (c+delta L r)/(gaugePhase g c * theta (twist g false) (twist g true) r)

theorem theta_add (hz : z ≠ 0) (hw : w ≠ 0) (p q : Tile) :
    theta z w (p+q) = theta z w p * theta z w q := by
  simp only [theta,Prod.fst_add,Prod.snd_add,zpow_add₀ hz,zpow_add₀ hw]; ring

theorem delta_add (L : ℕ) (p q : Tile) :
    delta L (p+q) = delta L p + delta L q := by simp [delta]
theorem delta_shift (L : ℕ) (a : Axis) : delta L (shift a) = offset L a := by
  fin_cases a <;> simp [delta,shift,offset]

omit [NeZero L] in
theorem thread_zero (g : Gauge L) (c : Cell L) : thread g c 0 = 1 := by
  have hn := norm_ne_zero_iff.mp (by rw [gauge_unit]; norm_num : ‖gaugePhase g c‖ ≠ 0)
  rw [thread,show delta L 0 = 0 by ext <;> simp [delta],add_zero]
  simp [theta,hn]

theorem thread_step (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) (d : Bool) :
    thread g c (r+shift (axis d)) = thread g c r * sg (g (c+delta L r,d)) := by
  have hn (d) : twist g d ≠ 0 := norm_ne_zero_iff.mp (by rw [Paths.twist_norm]; norm_num)
  have he : offset L (axis d) = step d := by cases d <;> rfl
  have ht : theta (twist g false) (twist g true) (shift (axis d)) = twist g d := by
    cases d <;> simp [theta,shift,axis]
  rw [thread,thread,theta_add (hn _) (hn _),ht,delta_add,delta_shift,he,← add_assoc,
    gauge_step hl hg,route]
  have := hn d
  rw [← mul_assoc (gaugePhase g c),div_mul_eq_mul_div]
  conv_rhs => rw [← mul_div_mul_right _ _ this]
  congr 1; ring

theorem whole_line (f : ℤ → Prop) (h₀ : f 0) (hs : ∀ n, f (n+1) ↔ f n) : ∀ n, f n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h₀
  | succ n ih => exact (hs _).mpr ih
  | pred n ih => apply (hs _).mp; simpa using ih

theorem whole_plane (f : Tile → Prop) (h₀ : f 0)
    (hs : ∀ r d, f (r+shift (axis d)) ↔ f r) : ∀ p, f p := by
  have hx : ∀ i : ℤ, f (i,0) := whole_line _ h₀ fun n => by simpa [shift,axis] using hs (n,0) false
  rintro ⟨i,j⟩
  exact whole_line (fun y => f (i,y)) (hx i) (fun n => by simpa [shift,axis] using hs (i,n) true) j

theorem thread_sq (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) :
    thread g c r * thread g c r = 1 := by
  apply whole_plane (fun r => thread g c r * thread g c r = 1) (by simp [thread_zero]) _ r
  intro p b
  rw [thread_step hl hg,mul_mul_mul_comm,sg_mul,Bool.xor_self,show sg false = 1 from rfl,mul_one]

theorem thread_real (hl : Even L) (hg : nflux g = 0) (c : Cell L) (r : Tile) :
    star (thread g c r) = thread g c r := by
  rcases sq_eq_one_iff.mp (show thread g c r ^ 2 = 1 by rw [sq,thread_sq hl hg]) with h|h <;>
    simp [h]

end PlaneSpin
end Kitaev
