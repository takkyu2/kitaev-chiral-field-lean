module

public import Chiral.DiskRows

/-!
# Normalization of every row of a nonzero real flat spectral projection
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A E G : Op n} {ρ u : ℝ}

omit [DecidableEq n] in
theorem outer_diag (A : Op n) (i : n) :
    (A*star A) i i = (↑(∑ j, ‖A i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

omit [DecidableEq n] in
theorem outer_mass (A : Op n) (i : n) : atD (A*star A) i = ∑ j, ‖A i j‖^2 := by
  rw [atD,outer_diag,Complex.ofReal_re]

theorem disk_proj (c : Chart G) (u : ℝ) : IsStarProjection (diskOp c u) := by
  refine ⟨?_,c.star_eval _⟩
  change diskOp c u * diskOp c u = _
  rw [diskOp,c.mul_eval]
  apply c.eval_eq
  intro i
  unfold disk
  split <;> norm_num

theorem disk_real (c : Chart G) (hg : Gᵀ = -G) (u : ℝ) :
    (diskOp c u)ᵀ = diskOp c u := by
  rw [diskOp,c.eval_transpose hg]
  simp only [abs_neg]

omit [DecidableEq n] in
theorem density_pos (he : IsStarProjection E) (hn : E ≠ 0) (hv : ∀ i, atD E i = ρ) :
    0 < ρ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have ht := outer_mass E i
  rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq,hv] at ht
  rw [ht]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr (show E i j ≠ 0 from hj))⟩

structure NormalRows (E A : Op n) : Prop where
  herm : star A = A
  symm : Aᵀ = A
  band : A * E = A
  unit : ∀ i, atD (A*star A) i = 1

omit [DecidableEq n] in
theorem normalized_rows (he : IsStarProjection E) (hn : E ≠ 0) (hs : Eᵀ = E)
    (hv : ∀ i, atD E i = ρ) : ∃ A, NormalRows E A := by
  have hρ := density_pos he hn hv
  let a := (Real.sqrt ρ)⁻¹
  refine ⟨a • E,by rw [star_smul,star_trivial,he.isSelfAdjoint.star_eq],
    by rw [Matrix.transpose_smul,hs],by rw [Matrix.smul_mul,he.isIdempotentElem.eq],fun i => ?_⟩
  have hh : a*a=ρ⁻¹ := by rw [← sq]; unfold a; rw [inv_pow,Real.sq_sqrt hρ.le]
  rw [star_smul,star_trivial,he.isSelfAdjoint.star_eq,Matrix.smul_mul,Matrix.mul_smul,
    he.isIdempotentElem.eq,smul_smul,hh]
  rw [show atD (ρ⁻¹ • E) i = ρ⁻¹ * atD E i by
    simp only [atD,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero],hv,inv_mul_cancel₀ hρ.ne']

end Shell
end Kitaev
