module

public import Chiral.SpinRepresentation

/-!
# The cyclic representation respects all local spin identities and adjoints
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {h : Common Q} {X Y Z : Expr} {z : ℂ}
variable {x y w : LocalVec h}

theorem test_ext {U V : Hilbert h →L[ℂ] Hilbert h}
    (he : ∀ x : LocalVec h, U (j h x) = V (j h x)) : U = V :=
  DFunLike.coe_injective ((dense_j h).equalizer U.continuous V.continuous (funext he))

theorem rep_eq (h : Common Q)
    (he : ∀ᶠ w in readings Q, X.eval w.t = Y.eval w.t) : rep h X = rep h Y := by
  apply test_ext
  intro x
  rw [rep_j,rep_j]
  apply j_ext
  filter_upwards [he] with w hw
  rw [left_eval,left_eval,hw]

theorem rep_one (h : Common Q) : rep h .one = 1 := by
  apply test_ext
  intro x
  rw [rep_j,one_apply_eq_self]
  exact j_ext (Eventually.of_forall fun w => by simp [left_eval,Expr.eval])

theorem rep_mul (h : Common Q) (X Y : Expr) :
    rep h (X.mul Y) = rep h X * rep h Y := by
  apply test_ext
  intro x
  rw [rep_j,mul_apply_eq_comp,rep_j,rep_j]
  exact j_ext (Eventually.of_forall fun w => by simp [left_eval,Expr.eval,mul_assoc])

theorem rep_add (h : Common Q) (X Y : Expr) :
    rep h (X.add Y) = rep h X + rep h Y := by
  apply test_ext
  intro x
  rw [rep_j,_root_.add_apply,rep_j,rep_j,← map_add]
  exact j_ext (Eventually.of_forall fun w => by simp [left_eval,Expr.eval,add_mul])

theorem rep_smul (h : Common Q) (z : ℂ) (X : Expr) :
    rep h (X.scale z) = z • rep h X := by
  apply test_ext
  intro x
  rw [rep_j,_root_.smul_apply,rep_j,← map_smul]
  exact j_ext (Eventually.of_forall fun w => by simp [left_eval,Expr.eval])

theorem left_adj (X : Expr) (x y : LocalVec h) :
    gram (left h X.adj x) y = gram x (left h X y) := by
  apply tendsto_nhds_unique (gram_limit _ _)
  apply (gram_limit _ _).congr
  intro w
  rw [finiteGram,finiteGram,left_eval,left_eval,Expr.eval,star_mul,star_star,mul_assoc]

theorem rep_adj (h : Common Q) (X : Expr) :
    rep h X.adj = ContinuousLinearMap.adjoint (rep h X) := by
  apply test_ext
  intro x
  have he (y : LocalVec h) : inner ℂ (rep h X.adj (j h x)) (j h y) =
      inner ℂ ((ContinuousLinearMap.adjoint (rep h X)) (j h x)) (j h y) := by
    rw [ContinuousLinearMap.adjoint_inner_left,rep_j,rep_j,inner_j,inner_j,left_adj]
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_left,sub_eq_zero]
  exact (dense_j h).induction_on (p := fun y => inner ℂ (rep h X.adj (j h x)) y =
    inner ℂ ((ContinuousLinearMap.adjoint (rep h X)) (j h x)) y) _
    (isClosed_eq (by fun_prop) (by fun_prop)) he

end GNS
end Kitaev
