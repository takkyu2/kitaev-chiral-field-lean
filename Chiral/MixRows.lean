module

public import Chiral.MixCompare
public import Chiral.TravelMask

/-!
# Localized generators as sums of row products in the doubled representation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

omit [DecidableEq n] [DecidableEq d] in
theorem mix_rows (C D : n → Op d) (U V : Op n) :
    mix C D (Uᵀ*V) = (2:ℝ)⁻¹ • ∑ i, row C U i * row D V i := by
  rw [mix_def]
  simp only [row_mul,Matrix.transpose_apply,Finset.mul_sum,Matrix.mul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => lhs; rw [Majorana.row]
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul]

omit [DecidableEq n] in
theorem row_cross {C D : n → Op d} (h : Pair C D) (U V : Op n) (i j : n) :
    row C U i * row D V j = -(row D V j * row C U i) := by
  simp only [Majorana.row,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h.cross,smul_neg,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable {L : ℕ} [NeZero L] {s : ℕ} {p : Cell L}

omit [Fintype d] [DecidableEq d] in
theorem row_pad (C : Pin L → Op d) (A : Op (Pin L)) (p : Cell L) (s : ℕ) (i : Pin L) :
    row C (pad p s * A) i = if i ∈ pins p s then row C A i else 0 := by
  by_cases hi : rad p (Patch.cell i) ≤ s
  · rw [row_local _ _ hi,ite_eq_left_iff.mpr (fun hn => (hn ((mem_pins i).mpr hi)).elim)]
  simp [Majorana.row,pad_mul_entry,near,mem_pins,hi]

theorem mix_pad (C D : Pin L → Op d) (A B : Op (Pin L)) (p : Cell L) (s : ℕ) :
    mix C D (A*pad p s*B) = (2:ℝ)⁻¹ • ∑ i ∈ pins p s, row C Aᵀ i * row D B i := by
  rw [mul_assoc,← transpose_transpose A,mix_rows,transpose_transpose]
  simp only [row_pad,mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]

theorem mix_hard (C D : Pin L → Op d) (B : Op (Pin L)) (p : Cell L) (s : ℕ) :
    mix C D (hard B (pad p s)) = (2:ℝ)⁻¹ • ∑ i ∈ pins p s,
      (row C Bᵀ i * row D B i + row C B i * row D Bᵀ i) := by
  rw [hard,mix_add,mix_pad,mix_pad,transpose_transpose,Finset.sum_add_distrib,smul_add]

end Shell
end Kitaev
