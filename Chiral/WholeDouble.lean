module

public import Chiral.CyclicSpin

/-!
# Self-adjoint Majoranas on the Hilbert direct sum of two spin sectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {D : Label → E →L[ℂ] E} {i j : Label}

theorem apply_majorana (D : Label → E →L[ℂ] E) (i : Label) (w : Double E) :
    majorana D i w = WithLp.toLp 2 (star (D i) w.snd,D i w.fst) := rfl

theorem majorana_star (D : Label → E →L[ℂ] E) (i : Label) :
    IsSelfAdjoint (majorana D i) := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  change inner ℂ ((ContinuousLinearMap.adjoint (D i)) u.snd) v.fst +
    inner ℂ (D i u.fst) v.snd = inner ℂ u.fst ((ContinuousLinearMap.adjoint (D i)) v.snd) +
      inner ℂ u.snd (D i v.fst)
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,add_comm]

theorem gamma_pair (D : Label → E →L[ℂ] E) (i j : Label) (w : Double E) :
    (majorana D i * majorana D j) w =
      WithLp.toLp 2 ((star (D i) * D j) w.fst,(D i * star (D j)) w.snd) := rfl

theorem majorana_square (hd : D i ∈ unitary (E →L[ℂ] E)) :
    majorana D i * majorana D i = 1 := by
  apply ContinuousLinearMap.ext
  intro w
  rw [gamma_pair,hd.1,hd.2]
  rfl

theorem majorana_anti (hi : D i ∈ unitary (E →L[ℂ] E))
    (hs : star (D i) * D j = -(star (D j) * D i)) :
    majorana D i * majorana D j = -(majorana D j * majorana D i) := by
  have he := congrArg (fun X => D i * X * star (D i)) hs
  simp only [← mul_assoc,hi.2,one_mul,mul_neg,neg_mul] at he
  rw [mul_assoc _ (D i),hi.2,mul_one] at he
  apply ContinuousLinearMap.ext
  intro w
  have hh : D i * star (D j) = -(D j * star (D i)) := by rw [he,neg_neg]
  rw [_root_.neg_apply,gamma_pair,gamma_pair,hs,hh]
  rfl

end BulkCAR
end Kitaev
