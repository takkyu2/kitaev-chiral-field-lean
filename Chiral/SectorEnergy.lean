module

public import Chiral.Winding
public import Chiral.FluxGap

/-!
# Uniform energy estimates sector by sector in the physical spin space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound Bloch Patch
open scoped MatrixOrder
variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ : ℝ}

def refEnergy (L : ℕ) [NeZero L] (x y κ : ℝ) :=
  Matter.energy x y κ (signedShift ex (blank L)) (signedShift ey (blank L))
def tolerance (L : ℕ) (x y κ : ℝ) := (L:ℝ)^2 * width x y κ L
def loopEnergy (g : Gauge L) (x y κ : ℝ) := floorEnergy (matrix g x y κ)
def low (L : ℕ) [NeZero L] (x y κ : ℝ) := refEnergy L x y κ - tolerance L x y κ
def high (L : ℕ) [NeZero L] (x y κ : ℝ) := refEnergy L x y κ + tolerance L x y κ

theorem tol_nonneg (L : ℕ) (x y κ : ℝ) : 0 ≤ tolerance L x y κ :=
  mul_nonneg (sq_nonneg _) (width_pos _ _ _ _).le

theorem gap_budget (hx : Near x) (hy : Near y) (hk : |κ| ≤ maxMass 80) :
    bulkGap x y κ ≤ 1 / 400000 := by
  have he : 12 * maxMass 80 ≤ 1/400000 := by norm_num [maxMass]
  apply (gap_upper hx hy κ).trans
  rw [leading]
  have ht := mul_le_mul_of_nonneg_left (strength_bounds hx hy).2 (show 0 ≤ 4*|κ| by positivity)
  linarith only [he,ht,hk]

theorem flat_interval (hL : 32 ≤ L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ maxMass 80) :
    low L x y κ ≤ loopEnergy g x y κ ∧ loopEnergy g x y κ ≤ high L x y κ := by
  have hf := (flat_iff (fun i => g (i,false)) (fun i => g (i,true))).mpr hg
  have he : |loopEnergy g x y κ - refEnergy L x y κ| ≤ tolerance L x y κ := by
    have hu := flat_splitting hx hy hk (hm.trans (maxMass_le _)) hL hf
      (norm_one (α := ℂ)) (norm_one (α := ℂ))
    simp only [vac,one_smul] at hu
    exact hu
  unfold low high
  rw [abs_le] at he
  constructor <;> linarith only [he.1,he.2]

theorem flux_interval (hL : 2^246 ≤ L) (hg : nflux g ≠ 0)
    (hx : Near x) (hy : Near y) (hm : |κ| ≤ maxMass 80) :
    low L x y κ + bulkGap x y κ ≤ loopEnergy g x y κ := by
  have hu : (nflux g:ℝ)/400000 ≤ loopEnergy g x y κ - refEnergy L x y κ :=
    flux_cost hx hy hm hL (fun i => g (i,false)) (fun i => g (i,true)) (Nat.one_le_iff_ne_zero.mpr hg)
  have he : (1:ℝ) ≤ (nflux g:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
  rw [low]
  linarith only [hu,he,gap_budget hx hy hm,tol_nonneg L x y κ]

theorem sector_lower (hL : 2 ≤ L) (g : Gauge L) (x y κ : ℝ) :
    loopEnergy g x y κ • sector g ≤ exactH L x y κ * sector g := by
  have hh := (legs L).vacuum_bound (matrix_star g x y κ) (matrix_skew g x y κ)
  have ht := compress_mono hh (sector_herm g)
  rw [compress_scalar (sector_proj g),restrict_eq (sector_proj g) (form_sector _ _),
    form_exact hL] at ht
  exact ht

theorem sector_excess (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    bulkGap x y κ • (countAt g x y κ * sector g) ≤
      exactH L x y κ * sector g - loopEnergy g x y κ • sector g := by
  have hh := (legs L).excess_lower (matrix_star g x y κ) (matrix_skew g x y κ)
    (matrix_unit hl hg hx hy hk) (matrix_lower hl hg hx hy hk)
  have ht := compress_mono hh (sector_herm g)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Matrix.mul_smul,Matrix.smul_mul,
    restrict_eq (sector_proj g) (form_sector _ _),mul_sub,sub_mul,
    restrict_eq (sector_proj g) (form_sector _ _),compress_scalar (sector_proj g),
    form_exact hL] at ht
  exact ht

theorem vacuum_exact (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) {P : Obs L}
    (hz : sector g * P = P) (hn : countAt g x y κ * P = 0) :
    exactH L x y κ * P = loopEnergy g x y κ • P := by
  let A := matrix g x y κ
  have ha := matrix_star g x y κ
  have ht := matrix_skew g x y κ
  have hu := matrix_unit hl hg hx hy hk
  have hm := order_of_norm (isHermitian_iff_isSelfAdjoint.mpr (mag_nonneg A).isSelfAdjoint)
    (le_refl ‖Matter.magnitude A‖)
  have hh := (legs L).excess_upper ha ht hu hm
  have hv := sub_nonneg.mpr ((legs L).vacuum_bound ha ht)
  have hzero : (form leg A - floorEnergy A • (1:Obs L)) * P = 0 := by
    obtain ⟨V,_⟩ := eigenbasis_exists (sector_herm g)
    apply frame_ext V
    intro i
    rw [zero_mulVec,← mulVec_mulVec]
    apply kernel_order hv hh
    rw [mulVec_mulVec,Matrix.smul_mul]
    change (_ • (countAt g x y κ * P)) *ᵥ _ = _
    rw [hn,smul_zero,zero_mulVec]
  rw [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at hzero
  have hv' := congrArg (· * P) (form_exact hL g x y κ)
  rw [mul_assoc,hz,mul_assoc,hz] at hv'
  exact hv'.symm.trans hzero

end Paths
end Kitaev
