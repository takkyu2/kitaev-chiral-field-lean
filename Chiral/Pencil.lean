module

public import Chiral.Dyadic

/-!
# A sharp circular determinant inequality for a Hermitian matrix and arbitrary unitary twist
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {U W T : Op ι} {d : ι → ℝ}

def expansion (d : ι → ℝ) (i : ι) := (max 1 |d i|)^2

omit [Fintype ι] [DecidableEq ι] in
theorem expansion_lower (d : ι → ℝ) (i : ι) : 1 ≤ expansion d i :=
  one_le_pow₀ (le_max_left _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem expansion_major (d : ι → ℝ) (i : ι) : d i * d i ≤ expansion d i := by
  simpa only [expansion,sq_abs,← sq] using
    pow_le_pow_left₀ (abs_nonneg (d i)) (le_max_right (1:ℝ) |d i|) 2

theorem exp_det (d : ι → ℝ) :
    ld (rd (expansion d)) = 2 * ∑ i, Real.posLog ‖(d i : ℂ)‖ := by
  have hd (i : ι) : 0 < expansion d i := zero_lt_one.trans_le (expansion_lower d i)
  rw [ld,rd,det_diagonal,norm_prod,Real.log_prod
    (fun i _ => norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (hd i).ne')),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd i),
    Real.posLog_eq_log_max_one (norm_nonneg _), Complex.norm_real,Real.norm_eq_abs,
    expansion, log_pow]
  norm_num

theorem hermitian_polar {d : ι → ℝ} (hw : W ∈ unitary (Op ι))
    (he : T = dress W (rd d)) (hu : U ∈ unitary (Op ι)) :
    1 ≤ dress W (rd (expansion d)) ∧
    star (-(star U * T)) * (-(star U * T)) ≤ dress W (rd (expansion d)) ∧
    ∃ S : Op ι, S ≤ 1 ∧ S.PosDef ∧ dress W (rd (expansion d)) * S = 1 := by
  have h1 : dress W (rd (fun _ => 1)) = 1 := by rw [rd_const,one_smul,dress_one hw]
  refine ⟨h1 ▸ dress_mono W (rd_mono (expansion_lower d)),?_,?_⟩
  · rw [star_neg,neg_mul_neg,star_mul,star_star,mul_assoc,← mul_assoc U,hu.2,one_mul,
      he, show star (dress W (rd d)) = dress W (rd d) from (dress_herm W (rd_herm d)).eq,
      ← dress_mul hw, rd_mul]
    exact dress_mono _ (rd_mono (expansion_major d))
  · let s (i : ι) := (expansion d i)⁻¹
    have hs (i : ι) : s i ≤ 1 := inv_le_one_of_one_le₀ (expansion_lower d i)
    have hd (i : ι) : 0 < expansion d i := zero_lt_one.trans_le (expansion_lower d i)
    have hi : dress W (rd (expansion d)) * dress W (rd s) = 1 := by
      rw [← dress_mul hw,rd_mul]
      simpa only [s,mul_inv_cancel₀ (hd _).ne'] using h1
    refine ⟨dress W (rd s), (dress_mono W (rd_mono hs)).trans h1.le,?_, hi⟩
    exact (nonneg_iff_posSemidef.mp
      (dress_nonneg W (rd_pos fun i => (inv_pos.mpr (hd i)).le))).posDef_iff_isUnit.mpr
        (isUnit_of_mul_isUnit_right (hi ▸ isUnit_one))

theorem untwisted_average (hw : W ∈ unitary (Op ι)) (he : T = dress W (rd d))
    (ht : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (T + z • (1 : Op ι))) :
    2 * av (fun z : ℂ => ld (T + z • (1 : Op ι))) = ld (dress W (rd (expansion d))) := by
  have hf (z : ℂ) :
      T + z • (1 : Op ι) = dress W (diagonal (fun i => z + (d i : ℂ))) := by
    rw [he,add_comm,← dress_one hw,← dress_smul,← dress_add]
    congr 1
    rw [rd,← diagonal_one, ← diagonal_smul,diagonal_add]
    simp
  have hn (z : ℂ) (hz : ‖z‖ = 1) (i : ι) : z + (d i : ℂ) ≠ 0 := by
    have h := (det_unit (ht z hz)).ne_zero
    rw [hf,dress,det_mul,det_mul,det_diagonal] at h
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h))) i
      (Finset.mem_univ i)
  have hc (i : ι) : Circ (fun z : ℂ => log ‖z + (d i : ℂ)‖) := by
    intro z hz
    exact ((continuous_id'.add (continuous_const (y := (d i : ℂ)))).norm.continuousAt.log
      (norm_ne_zero_iff.mpr (hn z (by simpa [Metric.mem_sphere] using hz) i))).continuousWithinAt
  rw [unitary_ld hw,exp_det]
  congr 1
  calc
    _ = av (fun z : ℂ => ∑ i, log ‖z + (d i : ℂ)‖) := by
      apply av_congr
      intro z hz
      rw [hf,unitary_ld hw,ld,det_diagonal,norm_prod,
        Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hn z hz i))]
    _ = _ := by
      rw [av_sum hc]
      exact Finset.sum_congr rfl fun i _ => circleAverage_log_norm_add_const_eq_posLog

/-- Rotating a Hermitian pencil by any unitary cannot raise its circle mean. -/
theorem pencil_comparison (ht : T.IsHermitian) (hu : U ∈ unitary (Op ι))
    (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (T + z • U))
    (h₀ : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (T + z • (1 : Op ι))) :
    av (fun z : ℂ => ld (T + z • U)) ≤ av (fun z : ℂ => ld (T + z • (1 : Op ι))) := by
  obtain ⟨W,hw,d,he⟩ := spectral_rd ht
  obtain ⟨hr,hv,S,hs,hp,hi⟩ := hermitian_polar hw he hu
  have hf (z : ℂ) : radial (-(star U*T)) 1 z = star U * (T + z • U) := by
    rw [radial,pow_one,pow_one,sub_neg_eq_add,add_comm,mul_add,Matrix.mul_smul,hu.1]
  have ho : offCircle (-(star U*T)) 1 := by
    intro z hz
    rw [hf]
    exact (left_unit (star_unit hu)).mul (h z hz)
  have hl := dyadic_le ho hr hs hp hi hv
  have ha : av (fun z => ld (radial (-(star U*T)) 1 z)) =
      av (fun z : ℂ => ld (T + z • U)) := by
    apply av_congr
    intro z hz
    rw [hf,left_ld (star_unit hu) (h z hz)]
  rw [ha,← untwisted_average hw he h₀] at hl
  linarith

end FluxBound
end Kitaev
