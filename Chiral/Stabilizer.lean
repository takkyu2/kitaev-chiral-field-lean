module

public import Chiral.SoftSpin
public import Chiral.ExteriorGauge

/-!
# The graded implementation of a stabilizer, including the far stem sign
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

variable {U A : Op d}

def parityLift (T : Op d) (e : Bit) := fromBlocks T 0 0 (sign₂ e • T)

theorem dressed_comm (ht : X ∈ unitary _) (he : dress X Y = Y) : Commute X Y := by
  have hh := congrArg (· * X) he
  rwa [dress,mul_assoc _ (star X),ht.1,mul_one] at hh

theorem signs_star (ht : X ∈ unitary _) (he : Cross X Y e) : Cross X (star Y) e := by
  have hd : dress X Y = sign₂ e • Y := by
    rw [dress,show X * Y = _ from he,Matrix.smul_mul,mul_assoc,ht.2,mul_one]
  have hh : dress X (star Y) = sign₂ e • star Y := by
    rw [← Matter.dress_star,hd,star_smul,Paths.sign_star]
  have hv := congrArg (· * X) hh
  rwa [dress,mul_assoc _ (star X),ht.1,mul_one,Matrix.smul_mul] at hv

omit [Fintype n] [DecidableEq n] in
theorem grade_implementation {i : n} (ht : X ∈ unitary _) (he : Cross X (C i) e) : Commute (parityLift X e) (gamma C i) := by
  have hh := signs_star ht he
  unfold Cross at *
  simp only [Commute,SemiconjBy,parityLift,gamma,fromBlocks_multiply,Matrix.smul_mul,
    Matrix.mul_smul,zero_mul,mul_zero,zero_add,add_zero,hh,he,smul_smul,sign₂_sq,one_smul]

theorem lift_grade (X : Op d) (e : Bit) : Commute (parityLift X e) (Swap.grade d) := by
  simp [Commute,SemiconjBy,parityLift,Swap.grade,fromBlocks_multiply]

theorem lift_input (ht : X ∈ unitary _) (he : Cross X U e) (hU : U ∈ unitary _)
    (hy : Commute X Y) (s : Bit) : Commute (parityLift X s) (extend hU Y) := by
  have hh := (he.mul_right_comm hy).mul_right (signs_star ht he)
  rw [bit_pair,cross_zero] at hh
  have hv : Commute (sign₂ s • X) (dress U Y) := hh.smul_left _
  simp only [Commute,SemiconjBy,parityLift,extend_apply,fromBlocks_multiply,
    zero_mul,mul_zero,zero_add,add_zero,hy.eq,hv.eq]

theorem comm_top {B : Op (d ⊕ d)} (he : Commute (parityLift X e) B) :
    Commute X (topLeft B) := by
  have hh := he.eq
  rw [← fromBlocks_toBlocks B] at hh ⊢
  simp only [parityLift,fromBlocks_multiply,fromBlocks_inj,zero_mul,mul_zero,add_zero] at hh
  exact hh.1

theorem slice_comm (h : Atom F) (he : Commute (left X) V) : Commute X (slice F V) := by
  rw [Commute,SemiconjBy,← slice_mul h,← mul_slice h,he.eq]

end Soft
end Kitaev
