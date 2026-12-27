module

public import Chiral.MatrixRoot

/-!
# Uniform approximation from local powers, without a density bound
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open FluxBound Bloch Real
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open LocalMoment Polynomial

variable {x y κ : ℝ} {X Y : Op ι}

theorem scaled_le [Nonempty ι] (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    scaled x y κ X Y ≤ 1 := by
  have hn : ‖scaled x y κ X Y‖ ≤ 1 := by
    rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<256⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by norm_num)) ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (generator_norm hx hy hk hX hY) 2
    linarith
  have he := (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one
    (scaled_pos X Y x y κ)).mp hn
  simpa using he

theorem spectral_contraction {A : Op ι} (ha : 0 ≤ A) (hb : A ≤ 1) (i : ι) :
    ∃ x a : ι → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1) ∧ (∀ j, 0 ≤ a j) ∧
      (∀ n : ℕ, atD (A^n) i = ∑ j, a j * x j^n) ∧
      atD (CFC.sqrt A) i = absSum x a := by
  obtain ⟨W,hw,e,he⟩ := spectral_rd (nonneg_iff_posSemidef.mp ha).isHermitian
  have hd : 0 ≤ rd e := by
    rw [← dress_cancel' hw (rd e),← he]
    exact dress_nonneg _ ha
  have h (j : ι) : 0 ≤ e j := by simpa [atD,rd] using atD_mono hd j
  have ht : rd e ≤ 1 := by
    rw [← dress_cancel' hw (rd e),← he]
    exact (dress_mono (star W) hb).trans_eq (dress_one (star_unit hw))
  have h' (j : ι) : e j ≤ 1 := by simpa [atD,rd] using atD_mono ht j
  refine ⟨e,(fun j => ‖W i j‖^2),h,h',fun _ => sq_nonneg _,fun n => ?_,?_⟩
  · rw [he,dress_pow hw,atD_dressed]
  rw [he,dress_sqrt hw h,atD_dressed,absSum]

theorem local_root_error {A B : Op ι} (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (i : ι) {k : ℕ} (he : ∀ n : ℕ, n < 2^(k+2) → atD (A^n) i = atD (B^n) i) :
    |atD (CFC.sqrt A) i - atD (CFC.sqrt B) i| ≤ 1/(2:ℝ)^k := by
  obtain ⟨u,a,hu,ha,hm,hr⟩ := spectral_measure ha i
  obtain ⟨v,b,hv,hv',hb,hn,hs⟩ := spectral_contraction hb hb' i
  have hg : Matches u a v b (2^(k+2)) := fun n h => by rw [← hm,← hn,he n h]
  have ht : ∑ j, b j = 1 := by simpa [atD] using (hn 0).symm
  rw [hr,hs]
  refine le_trans (matches_sqrt hg hu hv ha hb) (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← ht]
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hb j)
    (peak_bounds (hv j) (hv' j) (k+1)).2.1

end Matter
end Kitaev
