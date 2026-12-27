module

public import Chiral.RealDisk

/-!
# A normalized real Majorana row flips parity and nearly commutes with an interior observable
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
variable {A B G E : Op n} {C D : n → Op d} {i : n} {a t u w : ℝ}

variable {X : Op d} {I : Finset n}

theorem NormalRows.reflection (ha : NormalRows E A) (h : Legs C)
    (hh : star C = C) (i : n) : Reflection (row C A i) := by
  have hr (j : n) : star (A i j) = A i j := by
    rw [← Matrix.star_apply,ha.herm,← Matrix.transpose_apply A i j,ha.symm]
  have hc (j : n) : star (C j) = C j := congrFun hh j
  have he : star (row C A i) = row C A i := by
    simp only [Majorana.row,star_sum,star_smul,hr,hc]
  refine ⟨he,?_⟩
  have hv : (A * star A) i i = 1 := by
    rw [outer_diag,← outer_mass,ha.unit,Complex.ofReal_one]
  have hu := row_car h A i
  rw [hv,ha.herm,ha.symm,he,one_smul] at hu
  apply smul_right_injective (Op d) (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [two_smul,hu,two_smul,one_add_one_eq_two]

omit [DecidableEq n] in
theorem row_overlap (h : ∀ j, C j ∈ unitary (Op d))
    (ho : ∀ j, j ∉ I → Commute (C j) X)
    (hi : ∑ j ∈ I, ‖A i j‖ ≤ a) :
    ‖row C A i * X - X * row C A i‖ ≤ a * (2 * ‖X‖) := by
  let f (j : n) := A i j • (C j * X - X * C j)
  have hu (j : n) : ‖f j‖ ≤ ‖A i j‖*(2*‖X‖) := by
    unfold f
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [CStarRing.norm_coe_unitary_mul ⟨_,h j⟩,CStarRing.norm_mul_coe_unitary X ⟨_,h j⟩,two_mul]
  have he : row C A i * X - X * row C A i = ∑ j ∈ I, f j := by
    simp only [Majorana.row,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    apply (Finset.sum_subset (Finset.subset_univ I) _).symm
    intro j _ hj
    rw [(ho j hj).eq,sub_self,smul_zero]
  rw [he]
  apply ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hu j)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

end Shell
end Kitaev
