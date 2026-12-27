module

public import Chiral.LocalNumber

/-!
# A half-height cut and a dimension-free estimate on discarded columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B U : Op n} {v : n → ℝ}

omit [Fintype n] in
theorem rd_pos_iff : 0 ≤ rd v ↔ ∀ i, 0 ≤ v i := by
  refine ⟨fun h i => ?_,rd_pos⟩
  simpa [atD,rd] using atD_mono h i

omit [Fintype n] in
theorem rd_scale (v : n → ℝ) (t : ℝ) :
    t • rd v = rd (fun i => t * v i) := by
  ext i j
  by_cases h : i=j <;> simp [rd,h]

omit [Fintype n] in
theorem rd_one : rd (fun _ : n => 1) = 1 := by rw [rd_const,one_smul]

theorem undress_pos (hu : U ∈ unitary (Op n)) (h : 0 ≤ dress U (rd v)) :
    ∀ i, 0 ≤ v i := by
  apply rd_pos_iff.mp
  rw [← dress_cancel' hu (rd v)]
  exact dress_nonneg _ h

structure Half (P T : Op n) : Prop where
  proj : IsStarProjection P
  cost : P ≤ (2:ℝ) • T
  discard : ∀ X : Op n, ‖(1-P)*X‖ ≤ 2 * ‖(1-T)*X‖

theorem half_exists (ha : 0 ≤ A) : ∃ P, Half P A := by
  obtain ⟨W,hw,v,rfl⟩ := spectral_rd (isHermitian_iff_isSelfAdjoint.mpr ha.isSelfAdjoint)
  let p i := if 1/2 < v i then (1:ℝ) else 0
  let u i := if 1/2 < v i then 0 else (1-v i)⁻¹
  have hv := undress_pos hw ha
  have hn (i : n) : 0 ≤ u i := by
    unfold u
    split <;> first | exact le_rfl | exact inv_nonneg.mpr (by linarith)
  have hu (i : n) : u i ≤ 2 := by
    unfold u
    split
    · norm_num
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-v i)]
    linarith
  have hh : ‖dress W (rd u)‖ ≤ 2 := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0:ℝ) ≤ 2)
      (dress_nonneg _ (rd_pos hn)),Algebra.algebraMap_eq_smul_one,
      ← dress_one hw,← dress_smul,← rd_const]
    exact dress_mono W (rd_mono hu)
  have hd : 1-dress W (rd p) = dress W (rd u) * (1-dress W (rd v)) := by
    rw [← dress_one hw,← dress_sub,← dress_sub,← dress_mul hw,← rd_one,← rd_sub,← rd_sub,rd_mul]
    congr 2
    funext i
    dsimp [p,u]
    split
    · simp
    rw [sub_zero,inv_mul_cancel₀ (by linarith : 1-v i ≠ 0)]
  refine ⟨dress W (rd p),⟨?_,?_⟩,?_,fun X => ?_⟩
  · change dress _ _ * dress _ _ = _
    rw [← dress_mul hw,rd_mul]
    congr 2
    funext i
    simp only [p]
    split <;> norm_num
  · exact dress_herm _ (rd_herm _)
  · rw [← dress_smul,rd_scale]
    apply dress_mono
    apply rd_mono
    intro i
    dsimp [p]
    split <;> linarith [hv i]
  rw [hd,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem square_add (A B : Op n) :
    star (A-B)*(A-B) ≤ (2:ℝ) • (star A*A + star B*B) := by
  rw [← sub_nonneg,two_smul]
  convert star_mul_self_nonneg (A+B) using 1
  rw [star_add,star_sub]
  noncomm_ring

theorem trimmed (ha : 0 ≤ A) (hb : A ≤ 1) (hp : IsStarProjection B) :
    (1-B)*A*(1-B) ≤ (2:ℝ) • (A+B) := by
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have he := compress_mono hb (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint)
  rw [mul_one,hp.isIdempotentElem.eq] at he
  have hh := square_add V (V*B)
  have hu : star (V-V*B)*(V-V*B) = (1-B)*A*(1-B) := by
    rw [hv,star_sub,star_mul,hp.isSelfAdjoint.star_eq]
    noncomm_ring
  rw [hu,star_mul,hp.isSelfAdjoint.star_eq,mul_assoc B (star V),← mul_assoc (star V),← hv,
    ← mul_assoc B A B] at hh
  exact hh.trans (smul_le_smul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))

end Shell
end Kitaev
