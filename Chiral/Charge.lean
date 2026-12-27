module

public import Chiral.VacuumFibre

/-!
# Conservation of parity and sector under even rotations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {A : Op d}

omit [Fintype n] [DecidableEq n] in
theorem grade_anticomm (hg : Graded C J) (i : n) :
    Cross (first C i) (J ⊗ₖ J) 1 ∧ Cross (second C J i) (J ⊗ₖ J) 1 := by
  rw [first,second,left_app,cross_one,cross_one,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,hg.neg,one_mul,mul_one]
  constructor <;> ext <;> simp

theorem first_cross (hx : Cross J X e) :
    Cross (J ⊗ₖ J) (left X) e := by
  rw [Cross,left_app,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,
    show J*X = _ from hx,smul_kronecker]

omit [DecidableEq d] in
theorem cross_dress {A B : Op d} (hc : Commute A B) (hd : Commute A (star B))
    (hx : Cross A X e) : Cross A (dress B X) e :=
  (Cross.comm_mul_right hc hx).mul_right_comm hd

theorem Fibre.slice_parity (h : Fibre C J Z F) (hv : Cross (J ⊗ₖ J) V e) :
    Cross J (slice F V) e := by
  have hh : left J * right F = right F * (J ⊗ₖ J) := by
    rw [left_app,right_app,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul,
      mul_one,h.right_grade]
  have ht : right F * left J = (J ⊗ₖ J) * right F := by
    rw [left_app,right_app,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
      mul_one,h.positive]
  have hc : Cross (left J) (right F * V * right F) e := by
    unfold Cross at *
    rw [← mul_assoc,← mul_assoc,hh,mul_assoc (right F) (J ⊗ₖ J) V,hv,Matrix.mul_smul,
      Matrix.smul_mul,mul_assoc _ (right F) (left J),ht]
    simp only [mul_assoc]
  rw [← slice_corner h.atom,Cross,left_app,← mul_kronecker_mul,← mul_kronecker_mul,
    one_mul,mul_one,← smul_kronecker] at hc
  exact corner_injective h.atom.proj h.atom.ne hc

theorem Fibre.charge (h : Fibre C J Z F) (hw : EvenOp (first C) (second C J) W)
    (hs : EvenOp (first C) (second C J) (star W)) (hx : Cross J X e) :
    Cross J (channel F W X) e := by
  have hc {V : Op (d × d)} (he : EvenOp (first C) (second C J) V) :
      Commute (J ⊗ₖ J) V := (he _ 1 (fun i => (grade_anticomm h.gen i).1)
        (fun i => (grade_anticomm h.gen i).2)).symm
  exact h.slice_parity (cross_dress (hc hw) (hc hs) (first_cross hx))

theorem Fibre.stay (h : Fibre C J Z F) (hw : EvenOp (first C) (second C J) W)
    (hs : EvenOp (first C) (second C J) (star W)) (hx : Z * X * Z = X) :
    Z * channel F W X * Z = channel F W X := by
  have hc {V : Op (d × d)} (he : EvenOp (first C) (second C J) V) :
      Commute (left Z) V := (he _ 0 (fun i => cross_zero.mpr ((h.central i).map left).symm)
        (fun i => cross_zero.mpr (tensor_comm h.parity.symm _))).symm
  rw [← channel_module h.atom (hc hw) (hc hs),hx]

theorem Fibre.contract_stay (h : Fibre C J Z F) (hx : Z * X * Z = X)
    (u : n → ℂ) (e : Bit) : Z * contract C u e X * Z = contract C u e X := by
  have hc : Commute Z (evalRow C u) := Commute.sum_right _ _ _ fun i _ => (h.central i).smul_right _
  rw [contract_eq,grad_def,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← mul_assoc Z (evalRow C u),hc.eq,mul_assoc,mul_assoc,← mul_assoc Z X Z,hx]
  simp only [← mul_assoc]
  rw [mul_assoc _ (evalRow C u),← hc.eq,← mul_assoc,hx]

end Soft
end Kitaev
