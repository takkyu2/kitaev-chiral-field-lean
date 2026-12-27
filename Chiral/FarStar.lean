module

public import Chiral.FarEnds
public import Chiral.Polar

/-!
# A commuting approximation to the full six-term star
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled

def starField (x y w : ℝ) : Family := fun t => responseStar x y w (t.center,t.flip)

namespace Orbit

theorem protected_six {F : Axis → Axis → Axis → Sheet} (h : ∀ a b c, Protected (F a b c)) :
    Protected (fun o => six fun a b c => F a b c o) := by
  unfold six
  refine Protected.sum _ (F := fun a o =>
    ∑ b, ∑ c, if distinct a b c then F a b c o else 0) fun a => ?_
  refine Protected.sum _ (F := fun b o =>
    ∑ c, if distinct a b c then F a b c o else 0) fun b => ?_
  refine Protected.sum _ (F := fun c o => if distinct a b c then F a b c o else 0) fun c => ?_
  by_cases hd : distinct a b c
  · simp only [ite_eq_left hd]; exact h a b c
  simp only [ite_eq_right hd]; exact Protected.zero

theorem protected_star (hw : 0 < w) : Protected (watch (starField 1 1 w)) := by
  refine (protected_six (F := fun a b c o => tricom 1 1 w (pair a o) (pair b o)
    (pair c o)) fun a b c => ?_).neg
  exact (((((protected_pair a).add (protected_pair a)).add (protected_slow hw a)).comm
    (protected_tilt hw b)).comm (protected_tilt hw c)).smul (1/6)

end Orbit

end PlaneSpin
end Kitaev
