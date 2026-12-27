module

public import Chiral.ChartLaws
public import Chiral.SweepLeak

/-!
# Dimension-free bounds and annihilation for individual Clifford rows
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {A B X : Op n} {P : Op d} {i : n}

theorem row_car (h : Legs U) (A : Op n) (i : n) :
    star (row U A i) * row U A i +
      star (row U (star A)ᵀ i) * row U (star A)ᵀ i = (A * star A) i i • (2:Op d) := by
  simp only [Majorana.row,star_sum,star_smul,Matrix.transpose_apply,Matrix.star_apply,
    star_star,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  have he (j k : n) :
      (A i k * star (A i j)) • (star (U j) * U k) +
      (star (A i j) * A i k) • (star (U k) * U j) =
      (A i k * star (A i j)) • (if j=k then (2:Op d) else 0) := by
    rw [mul_comm (star _),← smul_add,h.car]
  simp only [he,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_smul,
    Matrix.mul_apply,Matrix.star_apply]

theorem row_norm_sq [Nonempty d] (h : Legs U) (A : Op n) (i : n) :
    ‖row U A i‖^2 ≤ 2*‖(A * star A) i i‖ := by
  have hl := le_add_of_nonneg_right (a := star (row U A i) * row U A i)
    (star_mul_self_nonneg (row U (star A)ᵀ i))
  rw [row_car h] at hl
  rw [sq,← CStarRing.norm_star_mul_self]
  apply (CStarAlgebra.norm_le_norm_of_le_of_nonneg hl (star_mul_self_nonneg _)).trans
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    rw [← one_add_one_eq_two]; apply (norm_add_le _ _).trans; norm_num) (norm_nonneg _)

theorem row_norm [Nonempty d] (h : Legs U) (A : Op n) (i : n) :
    ‖row U A i‖ ≤ 2*‖A‖ := by
  have hv := SignApprox.entry_le (A * star A) i i
  rw [norm_outer] at hv
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [row_norm_sq h A i,hv,sq_nonneg ‖A‖]

omit [DecidableEq n] in
theorem row_kill (hp : IsStarProjection A) (he : form U A * P = 0) (B : Op n) (i : n) :
    row U (B*A) i * P = 0 := by
  have ht : star A*A=A := by rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  have hz : form U (star A*A) * P = 0 := by rw [ht,he]
  rw [form_sq,Matrix.smul_mul,smul_eq_zero,or_iff_right (by norm_num : (2:ℝ)⁻¹ ≠ 0)] at hz
  have hv := congrArg (star P * ·) hz
  rw [mul_zero,Finset.sum_mul,Finset.mul_sum] at hv
  have hu (j : n) : star P * (star (row U A j) * row U A j * P) =
      star (row U A j * P) * (row U A j * P) := by rw [star_mul]; simp only [mul_assoc]
  simp_rw [hu] at hv
  have hh (j : n) : row U A j * P = 0 :=
    star_mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => star_mul_self_nonneg _)).mp hv j (Finset.mem_univ _))
  rw [row_mul,Finset.sum_mul]
  simp only [Matrix.smul_mul,hh,smul_zero,Finset.sum_const_zero]

end Shell
end Kitaev
