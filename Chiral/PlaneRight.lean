module

public import Chiral.PlaneOrient

/-!
# Vacuum integration by parts with an explicit central-band error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C : n → Op d} {R X Y J : Op d} {B D A : Op n} {i j : n}
variable {a b : ℝ} {z : ℂ}


omit [DecidableEq n] [DecidableEq d] in
theorem annihilate_square (h : EmptyRows C B R) :
    EmptyRows C (B*B) R := by
  intro i
  rw [row_mul,Finset.sum_mul]
  simp only [Matrix.smul_mul,h _,smul_zero,Finset.sum_const_zero]

omit [Fintype d] [DecidableEq d] in
theorem split_row (B : Op n) (C : n → Op d) (i : n) :
    row C (B*B) i + row C (Bᵀ*Bᵀ) i + row C (soft B) i = C i := by
  rw [soft,hard,mul_one,mul_one,← row_split C (B*B+Bᵀ*Bᵀ) i]
  simp only [Majorana.row,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem left_vanish (h : EmptyRows C B R) (hr : State R) (hb : star B = B)
    (hc : ∀ i, Reflection (C i)) (i : n) : R * row C Bᵀ i = 0 := by
  have hh (j : n) : star (B i j) = B j i := by rw [← Matrix.star_apply,hb]
  have hv := congrArg star (h i)
  rw [star_mul,hr.1.isHermitian.star_eq,star_zero] at hv
  simpa only [Majorana.row,star_sum,star_smul,hh,fun j => (hc j).herm.star_eq,transpose_apply] using hv

theorem small_remainder (h : EmptyRows C B R) (hr : State R) (hb : star B = B)
    (hc : ∀ i, Reflection (C i)) (hi : ‖row C (soft B) i‖ ≤ a) (hx : ‖X‖ ≤ 1) :
    ‖mean R (C i * X) - mean R (row C (B*B) i*X+X*row C (B*B) i)‖ ≤ a := by
  have hp := annihilate_square h
  have hu : R*row C (Bᵀ*Bᵀ) i = 0 := by
    rw [← transpose_mul]; exact left_vanish hp hr (by rw [star_mul,hb]) hc i
  have hl : mean R (row C (Bᵀ*Bᵀ) i*X) = 0 := by
    rw [mean,← mul_assoc,hu,zero_mul,trace_zero]
  have hz : mean R (X*row C (B*B) i) = 0 := by
    rw [mean,← mul_assoc,trace_mul_comm,← mul_assoc,hp i,zero_mul,trace_zero]
  rw [← split_row B C i,add_mul,add_mul,mean_add,mean_add,mean_add,hl,hz,add_zero,add_sub_cancel_left]
  exact (norm_mean_le hr _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hi))

theorem row_anticomm (h : Graded C J) (B : Op n) (i j : n) :
    row C B i*C j+C j*row C B i = B i j • (2:Op d) := by
  rw [Majorana.row,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_add]
  have hh (k) := (Soft.graded_legs h).car k j
  simp only [(fun k => (h.gen k).herm.star_eq)] at hh
  simp only [hh,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end PlaneSpin
end Kitaev
