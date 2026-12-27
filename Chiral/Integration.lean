module

public import Chiral.Swap
public import Chiral.Clamp

/-!
# Integration by parts in a pure Clifford vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Majorana
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {R X Y : Op d} {P Q : Op n}

/-- A right vacuum equation. This definition works for mixed states as well. -/
def EmptyRows (C : n → Op d) (P : Op n) (R : Op d) := ∀ i, row C P i * R = 0

theorem empty_iff (hp : Polar P) : EmptyRows C P R ↔ form C P * R = 0 := by
  have he : star P * P = P := by
    rw [show star P = P from hp.proj.isSelfAdjoint,hp.proj.isIdempotentElem.eq]
  generalize h : form C P = T
  have ht : T = (2:ℝ)⁻¹ • ∑ k, star (row C P k) * row C P k := by
    rw [← form_sq,he,h]
  rw [ht,Matrix.smul_mul,smul_eq_zero,or_iff_right (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  constructor
  · intro hh
    simp only [Finset.sum_mul,mul_assoc,show ∀ i, row C P i * R = 0 from hh,
      mul_zero,Finset.sum_const_zero]
  intro hh i
  have hz := congrArg (star R * ·) hh
  rw [mul_zero,Finset.sum_mul,Finset.mul_sum] at hz
  have he (i : n) : star R * (star (row C P i) * row C P i * R) =
      star (row C P i * R) * (row C P i * R) := by rw [star_mul]; simp only [mul_assoc]
  simp_rw [he] at hz
  apply star_mul_self_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => star_mul_self_nonneg _)).mp hz i
    (Finset.mem_univ _)

omit [Fintype d] [DecidableEq d] in
theorem row_split (C : n → Op d) (P : Op n) (i : n) :
    row C P i + row C (1-P) i = C i := by
  rw [Majorana.row,Majorana.row,← Finset.sum_add_distrib]
  simp [Matrix.one_apply,sub_smul,ite_smul]

theorem row_dual (hp : Polar P) (hc : ∀ i, Reflection (C i)) (i : n) :
    star (row C P i) = row C (1-P) i := by
  have he (j : n) : star (P i j) = P j i := by
    rw [← Matrix.star_apply,show star P = P from hp.proj.isSelfAdjoint]
  rw [← hp.comp]
  simp only [Majorana.row,star_sum,star_smul,he,fun j => (hc j).herm.star_eq,transpose_apply]

theorem EmptyRows.left (he : EmptyRows C P R) (hp : Polar P) (hc : ∀ i, Reflection (C i))
    (hr : State R) (i : n) : R * row C (1-P) i = 0 := by
  have hz := congrArg star (he i)
  rwa [star_mul,row_dual hp hc,hr.1.isHermitian.star_eq,star_zero] at hz

omit [DecidableEq n] [DecidableEq d] in
theorem row_mean (R X : Op d) (C : n → Op d) (P : Op n) (i : n) :
    mean R (row C P i * X + X * row C P i) =
      ∑ j, P i j * mean R (C j * X + X * C j) := by
  simp only [Majorana.row,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    mean_add,mean_sum,mean_smul,mul_add,Finset.sum_add_distrib]

theorem EmptyRows.forward (he : EmptyRows C P R) (hp : Polar P)
    (hc : ∀ i, Reflection (C i)) (hr : State R) (X : Op d) (i : n) :
    mean R (C i * X) = ∑ j, P i j * mean R (C j * X + X * C j) := by
  rw [← row_mean,mean_add,← row_split C P i,add_mul,mean_add]
  congr 1
  rw [mean,mean,← mul_assoc,he.left hp hc hr,zero_mul,← mul_assoc,trace_mul_comm,
    ← mul_assoc,he i,zero_mul]

theorem EmptyRows.backward (he : EmptyRows C P R) (hp : Polar P)
    (hc : ∀ i, Reflection (C i)) (hr : State R) (X : Op d) (i : n) :
    mean R (X * C i) = ∑ j, (1-P) i j * mean R (C j * X + X * C j) := by
  rw [← row_mean,mean_add,← row_split C P i,mul_add,mean_add]
  congr 1
  rw [mean,mean,← mul_assoc,← mul_assoc,he.left hp hc hr,zero_mul,trace_mul_comm,
    ← mul_assoc,he i,zero_mul]

omit [DecidableEq d] in
theorem mean_real (R X : Op d) (r : ℝ) :
    mean R (r • X) = (r:ℂ) * mean R X := by rw [← Complex.coe_smul,mean_smul]

def evaluate (R : Op d) : Op d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => mean R A
      map_add' := fun A B => mean_add _ _ _
      map_smul' := fun r A => by simp [mean_real,Complex.real_smul] }

end Swap
end Kitaev
