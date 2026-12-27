module

public import Chiral.EnergyDensity

/-!
# A uniform quadratic flux-density estimate for all states in the first three levels
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

section States
variable {d : Type} [Fintype d] [DecidableEq d] {R A B P : Op d}

theorem re_mean_mono (hs : State R) (h : A ≤ B) : (mean R A).re ≤ (mean R B).re := by
  have ht : 0 ≤ mean R (B-A) := by
    obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr hs.1)
    have hv := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same U).trace_nonneg
    rw [trace_mul_cycle] at hv
    rw [mean,hu,star_eq_conjTranspose]
    exact hv
  rw [mean_sub,sub_nonneg] at ht
  exact (Complex.le_def.mp ht).1

omit [DecidableEq d] in
theorem mean_proj (hs : State R) (hp : P * R = R) : mean R P = 1 := by
  rw [mean,trace_mul_comm,hp,hs.2]

theorem scalar_min [Nonempty d] (ha : A.IsHermitian) {a : ℝ} (h : a • (1:Op d) ≤ A) :
    a ≤ E A 1 := by
  apply lower_by_subspace (P := 0) ha (by constructor <;> simp [IsSelfAdjoint,IsIdempotentElem])
    (by simp) Fintype.card_pos
  simpa using h

end States

def densityError (L : ℕ) (J : ℝ) (h : Triple) :=
  2 * slack L + (L:ℝ)^2 * cost (barrier/12) J h

theorem retained (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (J : ℝ) (h : Triple) :
    (E (total L x y J h κ) 3 - densityError L J h) • (1:Obs L) + barrier • F L ≤
      total L x y J h κ := by
  have hu := perturbed_lower hL hl hx hy hm (div_pos barrier_pos (by norm_num : (0:ℝ)<12)) J h
  rw [show 2*barrier-12*(barrier/12) = barrier by ring] at hu
  refine le_trans (add_le_add ?_ le_rfl) hu
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  unfold densityError
  linarith only [third hL hl hx hy hm J h]

theorem energy_width (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (J : ℝ) (h : Triple) :
    E (total L x y J h κ) 3 - E (total L x y J h κ) 1 ≤ densityError L J h := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  rw [sub_le_comm]
  exact scalar_min (total_herm hs _ _ _ _ _)
    (le_trans (le_add_of_nonneg_right (smul_nonneg barrier_pos.le (F_nonneg L)))
      (retained hL hl hx hy hm J h))

theorem flux_in_cut (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) {B : Frame (Space L)} (hb : Diagonalizes (total L x y J h κ) B) :
    barrier • (band B * F L * band B) ≤ densityError L J h • band B := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hd := five_le_dim L hs
  have hu := (compress_mono (retained hL hl hx hy hm J h) (cut_hermitian B 3)).trans
    (hb.upper (total_herm hs _ _ _ _ _) (by omega))
  rw [mul_add,add_mul,compress_scalar (cut_proj B 3),Matrix.mul_smul,Matrix.smul_mul,
    ← le_sub_iff_add_le',← sub_smul,sub_sub_cancel] at hu
  exact hu

theorem flux_density (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) {B : Frame (Space L)} (hb : Diagonalizes (total L x y J h κ) B)
    {R : Obs L} (hr : InBand B R) :
    (mean R (F L)).re / (L:ℝ)^2 ≤
      (2 * slack L / (L:ℝ)^2 + cost (barrier/12) J h) / barrier := by
  have he := re_mean_mono hr.1 (flux_in_cut hL hl hx hy hm hb)
  simp only [← Complex.coe_smul,mean_smul,hr.1.compress (isHermitian_iff_isSelfAdjoint.mpr (band_proj B).isSelfAdjoint) hr.2,
    mean_proj hr.1 hr.2,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_one,densityError] at he
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [le_div_iff₀ barrier_pos,div_mul_eq_mul_div]
  field_simp
  linarith only [he]

end Coupled
end Kitaev
