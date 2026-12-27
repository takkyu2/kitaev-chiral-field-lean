module

public import Chiral.GapRay

/-!
# Band projection variation from the off-diagonal residual
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}
variable {K U V Q : Op d} {D : Frame d}

theorem proj_left (hp : IsStarProjection P) (A : Op d) : ‖P*A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Swap.proj_norm hp))

theorem proj_right (hp : IsStarProjection P) (A : Op d) : ‖A*P‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Swap.proj_norm hp))

theorem band_overlap (hd : 4 ≤ Fintype.card d)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hk : K.IsHermitian) (hD : Diagonalizes K D)
    (hg : 0 < g) (hs : E K 3 + g ≤ E H 4) :
    ‖(1-band F) * band D‖ ≤ 3 * (g⁻¹ * ‖(1-band F)*(H-K)*band D‖) := by
  apply bottom_cols (by omega)
  intro i hi
  have ht : val K i + g ≤ E H 4 := (add_le_add_left
    (E_mono hk (Nat.succ_pos _) hi (by omega)) g).trans hs
  rw [ray_measure hh hf hg ht (block_l hD i)]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul (ray_size hh F hg ht) _ (norm_nonneg _) (by positivity)
  simpa only [mul_assoc _ (band D),first_mul,ite_eq_left hi] using
    proj_right (pure_proj D i) ((1-band F)*(H-K)*band D)

theorem proj_difference (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    ‖P-Q‖ ≤ ‖(1-P)*Q‖ + ‖(1-Q)*P‖ := by
  have he : P-Q = star ((1-Q)*P) - (1-P)*Q := by
    rw [star_mul,star_sub,star_one,show star P = P from hp.isSelfAdjoint,
      show star Q = Q from hq.isSelfAdjoint]
    noncomm_ring
  exact (congrArg norm he).le.trans
    ((norm_sub_le _ _).trans_eq (by rw [norm_star,add_comm]))

theorem cross_err (hp : IsStarProjection P) (Q A : Op d) :
    ‖(1-P)*A*Q‖ ≤ ‖(1-P)*A*P‖ + ‖A‖ * ‖P-Q‖ ∧
    ‖(1-Q)*A*P‖ ≤ ‖(1-P)*A*P‖ + ‖A‖ * ‖P-Q‖ := by
  constructor
  · have he : (1-P)*A*Q = (1-P)*A*P - (1-P)*A*(P-Q) := by noncomm_ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (proj_left hp.one_sub A) (norm_nonneg _))) _)
  have he : (1-Q)*A*P = (1-P)*A*P + (P-Q)*(A*P) := by noncomm_ring
  rw [he,mul_comm ‖A‖]
  exact (norm_add_le _ _).trans (add_le_add_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (proj_right hp A) (norm_nonneg _))) _)

theorem gap_close (hd : 4 ≤ Fintype.card d)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hk : K.IsHermitian) (hD : Diagonalizes K D)
    (hg : 0 < g) (hs : g ≤ E H 4 - E H 3) (he : 24 * ‖K-H‖ ≤ g) :
    ‖band D - band F‖ ≤ 24/g * ‖(1-band F)*(K-H)*band F‖ := by
  have hn := norm_nonneg (K-H)
  have h₁ := spectral_weyl_le hk hh (k := 2) (by omega) (le_refl ‖K-H‖)
  have h₂ := spectral_weyl_le hh hk (k := 3) hd (norm_sub_rev H K).le
  have ha := band_overlap hd hh hf hk hD (half_pos hg) (by norm_num at h₁; linarith)
  have hb := band_overlap hd hk hD hh hf (half_pos hg) (by norm_num at h₂; linarith)
  rw [← neg_sub K H,mul_neg,neg_mul,norm_neg] at ha
  obtain ⟨hu,hv⟩ := cross_err (band_proj F) (band D) (K-H)
  have ht := (proj_difference (band_proj F) (band_proj D)).trans
    (add_le_add ha hb)
  rw [norm_sub_rev]
  field_simp at ht ⊢
  linarith only [ht,hu,hv,mul_le_mul_of_nonneg_right he (norm_nonneg (band F-band D))]

end Thermal
end Kitaev
