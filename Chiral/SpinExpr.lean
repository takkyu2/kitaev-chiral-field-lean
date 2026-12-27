module

public import Chiral.DuoBall

/-!
# Finite spin expressions at fixed integer displacements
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

theorem eval_sub (t : View) (X Y : Expr) : (sub X Y).eval t = X.eval t - Y.eval t := by
  simp [eval,sub,sub_eq_add_neg]

theorem eval_comm (t : View) (X Y : Expr) :
    (comm X Y).eval t = bracket (X.eval t) (Y.eval t) := by
  rw [comm,eval_sub,eval,eval,bracket]

theorem eval_many {ι : Type} (s : Finset ι) (X : ι → Expr) (t : View) :
    (many s X).eval t = ∑ i ∈ s, (X i).eval t := by
  have h (l : List ι) : ((l.map X).foldr add zero).eval t =
      (l.map fun i => (X i).eval t).sum := by
    induction l with
    | nil => simp [zero,eval]
    | cons i l ih => simp only [List.map_cons,List.foldr_cons,eval,ih,List.sum_cons]
  classical
  rw [many,h,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem supported (t : View) (X : Expr) : Local (t.center,false) X.span (X.eval t) := by
  induction X with
  | atom i => exact Local.single _ _ (t.distance _)
  | one => exact fun _ _ _ => Commute.one_left _
  | scale z X ih => exact fun i hi a => (ih i hi a).smul_left z
  | add X Y ih ik => exact (widen ih (le_max_left _ _)).add (widen ik (le_max_right _ _))
  | mul X Y ih ik => exact (widen ih (le_max_left _ _)).mul (widen ik (le_max_right _ _))
  | adj X ih =>
    intro i hi a
    rw [eval]
    change star _ * _ = _ * star _
    simpa only [star_mul,(σ_hermitian i a).isSelfAdjoint.star_eq] using
      congrArg star (ih i hi a).eq.symm

theorem paired (d : Duo) (X : Expr) : Matches (d := d) (fun n z => X.eval (d.t n z)) := by
  induction X with
  | atom i =>
    have he : (fun n z => (atom i).eval (d.t n z)) = letters d [i] := by
      funext n z
      simp [eval,letters,View.op]
    rw [he]
    exact letters_match _ _
  | one => exact one_match _
  | scale z X ih => exact ih.smul z
  | add X Y ih ik => exact ih.add ik
  | mul X Y ih ik => exact ih.mul ik
  | adj X ih => exact ih.adjoint

end Expr

end SpinLimit
end Kitaev
