module

public import Chiral.SpinExpr

/-!
# The full microscopic cell as a spin expression on the plane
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

namespace Expr

theorem next_site (t : View) (i : Strip) (a : Axis) :
    t.site (next i a) = nbr (t.site i) a := by
  rcases i with ⟨p,b⟩
  cases b
  · exact t.neighbor p a
  have hh := t.neighbor (p-PlaneSpin.shift a) a
  rw [sub_add_cancel] at hh
  change t.site (p-PlaneSpin.shift a,false) = nbr (t.site (p,true)) a
  rw [hh]
  generalize t.site _ = j
  cases j with
  | mk p b => cases b <;> simp [nbr]

theorem eval_pair (t : View) (ht : t.flip = false) (p : Tile) (a b : Axis) :
    (bondPair p a b).eval t = pair (bond t.side (t.point p) a) b := by
  simp only [bondPair,eval,View.atom,next_site]
  simp [View.site,ht,nbr,bond,pair,offset]

theorem eval_three (t : View) (ht : t.flip = false) (p : Tile) (b : Bool) (a : Axis) :
    (three (p,b) a).eval t = tripleSpin (t.point p,b) a := by
  simp only [three,eval,View.atom,next_site]
  simp [View.site,ht,tripleSpin]

theorem eval_cell (t : View) (ht : t.flip = false)
    (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (p : Tile) :
    (cell K J h κ p).eval t = Propagation.center K J h κ (t.point p) := by
  simp only [cell,eval_sub,eval,eval_many,eval_pair t ht,eval_three t ht,Propagation.center]
  simp [View.atom,View.site,ht]

end Expr

theorem compatible_center (d : Duo) (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    Compatible (d := d) (fun _ _ => Propagation.center K J h κ) := by
  intro p
  have he : (fun n z => Propagation.center K J h κ ((d.t n z).point p)) =
      (fun n z => (Expr.cell K J h κ p).eval (d.t n z)) :=
    funext fun n => funext fun z => (Expr.eval_cell _ (d.front n z) _ _ _ _ _).symm
  rw [he]
  exact Expr.paired _ _

end SpinLimit
end Kitaev
