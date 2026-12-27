module

public import Chiral.Swap

/-!
# Testing even Clifford rotations on a restricted family of generators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

/-- Every even product commutes with the joint graded commutant, including
when the representation has multiplicities. -/
def EvenOp (C D : n → Op d) (Y : Op d) :=
  ∀ (X : Op d) (e : Bit), (∀ i, Cross (C i) X e) → (∀ i, Cross (D i) X e) → Commute Y X

def Piece (C D : n → Op d) (I : Finset n) (e : Bit) (X : Op d) :=
  (∀ i, i ∉ I → Cross (C i) X e) ∧ ∀ i, Cross (D i) X e

def splitAt (J X : Op d) (e : Bit) := X + sign₂ e • (J*X*J)

theorem split_same (h : Reflection J) (X : Op d) (e : Bit) : Cross J (splitAt J X e) e := by
  unfold Cross splitAt
  rw [mul_add,Matrix.mul_smul,← mul_assoc,← mul_assoc,h.sq,one_mul,
    add_mul,Matrix.smul_mul,mul_assoc (J*X),h.sq,mul_one,smul_add,smul_smul,
    sign₂_sq,one_smul,add_comm]

theorem split_other (hJ : Cross V J 1) (hx : Cross V X e) (b : Bit) :
    Cross V (splitAt J X b) e := by
  have hh := (hJ.mul_right hx).mul_right hJ
  rw [add_comm (1:Bit) e,add_assoc,bit_pair,add_zero] at hh
  have ht := hh.smul_right (sign₂ b)
  unfold Cross at *
  rw [splitAt,mul_add,hx,ht,add_mul,smul_add]

omit [Fintype n] in
theorem EvenOp.outside (h : Pair C D) (hy : EvenOp C D Y)
    (hc : ∀ i ∈ I, Commute Y (C i)) (hx : Piece C D I e X) : Commute Y X := by
  induction I using Finset.induction_on generalizing e X with
  | empty => exact hy X e (fun i => hx.1 i (by simp)) hx.2
  | @insert i I hi ih =>
    have hv := hc i (Finset.mem_insert_self _ _)
    have hh : ∀ j ∈ I, Commute Y (C j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have he (j : n) (hj : j ∉ I) (hn : j ≠ i) : Cross (C j) (C i) 1 ∧ Cross (C j) X e :=
      ⟨cross_one.mpr (h.first _ _ hn),hx.1 j (by simp [hn,hj])⟩
    have hd (j : n) : Cross (D j) (C i) 1 := cross_one.mpr (h.swap.cross _ _)
    have h₁ : Piece C D I e (splitAt (C i) X e) := by
      refine ⟨fun j hj => ?_,fun j => split_other (hd j) (hx.2 _) _⟩
      by_cases hn : j=i
      · subst j; exact split_same (h.left _) _ _
      exact split_other (he j hj hn).1 (he j hj hn).2 _
    have h₂ : Piece C D I (1+e) (C i * splitAt (C i) X (1+e)) := by
      refine ⟨fun j hj => ?_,fun j => (hd j).mul_right (split_other (hd j) (hx.2 _) _)⟩
      by_cases hn : j=i
      · subst j; exact Cross.comm_mul_right (Commute.refl _) (split_same (h.left _) _ _)
      exact (he j hj hn).1.mul_right (split_other (he j hj hn).1 (he j hj hn).2 _)
    have hr := (ih hh h₁).add_right (hv.mul_right (ih hh h₂))
    rw [← mul_assoc (C i) (C i),(h.left i).sq,one_mul,splitAt,splitAt,sign₂_add,
      sign₂_one,neg_one_mul,neg_smul,add_add_add_comm,add_neg_cancel,add_zero] at hr
    change Y*X=X*Y
    have ht := hr.eq
    rw [mul_add,add_mul,← two_smul ℂ,← two_smul ℂ] at ht
    exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) ht

end Shell
end Kitaev
