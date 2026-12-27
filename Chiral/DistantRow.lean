module

public import Chiral.RealDisk

/-!
# Selecting one low row which interferes little with any specified set
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A E G : Op n} {ρ u : ℝ}

omit [DecidableEq n] in
theorem NormalRows.total (h : NormalRows E A) (I : Finset n) :
    ∑ i, ∑ j ∈ I, ‖A i j‖^2 = (I.card:ℝ) := by
  have hu (j : n) : ∑ i, ‖A i j‖^2 = 1 := by
    have hs (i : n) : A i j = A j i := by
      rw [← Matrix.transpose_apply A j i,h.symm]
    simp only [hs,← outer_mass,h.unit]
  rw [Finset.sum_comm]
  simp [hu]

omit [DecidableEq n] in
theorem NormalRows.select [Nonempty n] (h : NormalRows E A) (I : Finset n)
    {b : ℝ} (hb : 0 < b) (hc : b^2 ≤ Fintype.card n) :
    ∃ i, ∑ j ∈ I, ‖A i j‖ ≤ I.card/b := by
  have he : ∃ i, ∑ j ∈ I, ‖A i j‖^2 ≤ I.card/b^2 := by
    by_contra! hh
    have hu := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := n)) (fun i _ => hh i)
    rw [h.total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
    apply hu.not_ge
    exact (by field_simp : (I.card:ℝ) = b^2*(I.card/b^2)).trans_le
      (mul_le_mul_of_nonneg_right hc (by positivity))
  obtain ⟨i,hi⟩ := he
  refine ⟨i,le_of_sq_le_sq ?_ (by positivity)⟩
  have hv := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => ‖A i j‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ I.card)).trans_eq
    (by ring))

variable {L : ℕ} [NeZero L] {k : Gauge L} {x y κ : ℝ}

theorem flat_row (hl : Even L) (hf : nflux k = 0) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (c : Chart (matrix k x y κ)) (hn : diskOp c u ≠ 0) (I : Finset (Pin L)) :
    ∃ A i, NormalRows (diskOp c u) A ∧ ∑ j ∈ I, ‖A i j‖ ≤ I.card/(L:ℝ) := by
  have he (i : Pin L) : atD (diskOp c u) i =
      ((L:ℝ)^2)⁻¹ * ∑ j, disk u (bandHalf k x y κ j) := by
    rw [diskOp,bands_eval hl hf hx hy hk c (disk u),flat_diagonal]
  obtain ⟨A,ha⟩ := normalized_rows (disk_proj c u) hn (disk_real c (matrix_skew _ _ _ _) _) he
  obtain ⟨i,hi⟩ := ha.select I (by exact_mod_cast NeZero.pos L : 0 < (L:ℝ)) (by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,ZMod.card,Nat.cast_add,Nat.cast_mul,sq]
    exact le_add_of_nonneg_right (by positivity))
  exact ⟨A,i,ha,hi⟩

end Shell
end Kitaev
