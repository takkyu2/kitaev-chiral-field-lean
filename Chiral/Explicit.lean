module

public import Chiral.Band
public import Chiral.SpinCorrelation
public import Chiral.Chern

/-!
# Physical three-state band for explicit chirality with anisotropic exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Real Bloch Patch Physical Majorana Matter

variable {K : Triple} {x y κ : ℝ} {L : ℕ} [NeZero L]

theorem occupied_on_grid (hl : Even L) {g : Gauge L} (hg : nflux g = 0)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    1 - occupation (matrix g x y κ) = bundle (orbital g)
      (fun i => occupied x y κ (eigenphase g false i.1) (eigenphase g true i.2)) := by
  have he (z w : ℂ) : occupied x y κ z w =
      (2:ℝ)⁻¹ • (1 - (delta x y κ z w)⁻¹ • symbol x y κ z w) := by
    rw [occupied,← Complex.ofReal_inv,Complex.coe_smul,← Complex.ofReal_ofNat (n := 2),
      ← Complex.ofReal_inv,Complex.coe_smul]
  simp_rw [he]
  rw [bundle_smul,bundle_sub,bundle_one (orbital_unit _),matrix_bundle hl hg,occupation,
    (sheet_pair g hx hy hk).sign (orbital_unit _)]
  change 1 - (2:ℝ)⁻¹ • (1 + bundle (orbital g) (fun i =>
    (bandHalf g x y κ i)⁻¹ • sheet g x y κ i)) =
    (2:ℝ)⁻¹ • (1 - bundle (orbital g) (fun i =>
    (bandHalf g x y κ i)⁻¹ • sheet g x y κ i))
  rw [sub_eq_iff_eq_add,← smul_add,sub_add_add_cancel,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

/-- The quantitative hypotheses depend only on the given couplings. -/
def explicitRegime (K : Triple) (κ : ℝ) : Prop :=
  0 < K 2 ∧ Near (K 0 / K 2) ∧ Near (K 1 / K 2) ∧ κ ≠ 0 ∧ |κ / K 2| ≤ maxMass 80

def sizeCut (K : Triple) (κ : ℝ) := threshold (K 0/K 2) (K 1/K 2) (κ/K 2)
def spinRate (K : Triple) (κ : ℝ) := rate (K 0/K 2) (K 1/K 2) (κ/K 2)
def spinMass (K : Triple) (κ : ℝ) := K 2 * bulkGap (K 0/K 2) (K 1/K 2) (κ/K 2)
def spinLow (K : Triple) (κ : ℝ) (L : ℕ) [NeZero L] := K 2 * low L (K 0/K 2) (K 1/K 2) (κ/K 2)
def spinHigh (K : Triple) (κ : ℝ) (L : ℕ) [NeZero L] :=
  K 2 * high L (K 0/K 2) (K 1/K 2) (κ/K 2)
def spinWidth (K : Triple) (κ : ℝ) (L : ℕ) :=
  32 * K 2 * (L:ℝ)^2 * Real.exp (-(spinRate K κ * L))

omit [NeZero L] in
theorem size_ge (hL : sizeCut K κ ≤ L) : 2 ≤ L :=
  (by norm_num : 2 ≤ (2:ℕ)^246).trans (threshold_size hL)

theorem size_dim (hL : sizeCut K κ ≤ L) : 4 ≤ Fintype.card (Space L) :=
  le_trans (by decide : 4 ≤ 5) (five_le_dim L (size_ge hL))

theorem size_rate (hk : explicitRegime K κ) : 0 < spinRate K κ ∧ 0 < spinMass K κ := by
  obtain ⟨hz,hx,hy,hκ,_⟩ := hk
  have he := div_ne_zero hκ hz.ne'
  exact ⟨rate_pos hx hy he,mul_pos hz (gap_positive hx hy he)⟩

theorem scaled_window (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L) :
    ∃ P, Window (spinH K 0 0 κ L) P (spinLow K κ L) (spinHigh K κ L) (spinMass K κ) ∧
      flat L * P = P := by
  obtain ⟨hz,hx,hy,hκ,hm⟩ := hk
  obtain ⟨P,hP,hf⟩ := exact_window (threshold_size hL) hl hx hy (div_ne_zero hκ hz.ne') hm
  rw [zeroFlux_eq (size_ge hL)] at hf
  rw [scale_exact K hz]
  exact ⟨P,hP.scale hz,hf⟩

theorem width_eq (K : Triple) (κ : ℝ) (L : ℕ) [NeZero L] :
    spinHigh K κ L - spinLow K κ L = spinWidth K κ L := by
  unfold spinHigh spinLow high low spinWidth spinRate tolerance width
  ring

theorem width_gap (hk : explicitRegime K κ) (hL : sizeCut K κ ≤ L) :
    spinWidth K κ L ≤ spinMass K κ / 2 := by
  obtain ⟨hz,hx,hy,hκ,_⟩ := hk
  have hh := tolerance_gap hL hx hy (div_ne_zero hκ hz.ne')
  rw [← width_eq,spinHigh,spinLow,spinMass,high,low]
  linarith only [mul_le_mul_of_nonneg_left hh hz.le]

theorem physical_levels (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L) :
    let A := spinH K 0 0 κ L
    0 < spinRate K κ ∧ 0 < spinMass K κ ∧
    E A 3 - E A 1 ≤ spinWidth K κ L ∧
    spinMass K κ - spinWidth K κ L ≤ E A 4 - E A 3 ∧
    spinMass K κ / 2 ≤ E A 4 - E A 3 := by
  obtain ⟨P,hP,_⟩ := scaled_window hk hl hL
  obtain ⟨hc,hm⟩ := size_rate hk
  have hs := hP.spread hm.le
  have hg := hP.gap (size_dim hL)
  rw [width_eq] at hs hg
  exact ⟨hc,hm,hs,hg,by linarith only [hg,width_gap hk hL]⟩

theorem physical_flat (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L)
    {V : Frame (Space L)} (hv : Diagonalizes (spinH K 0 0 κ L) V) :
    flat L * band V = band V := by
  obtain ⟨P,hP,hf⟩ := scaled_window hk hl hL
  have hh : spinHigh K κ L < spinLow K κ L + spinMass K κ := by
    linarith only [width_eq K κ L,width_gap hk hL,(size_rate hk).2]
  rw [hP.band_eq (size_dim hL) hh hv,hf]

theorem physical_correlations (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L)
    {V : Frame (Space L)} (hv : Diagonalizes (spinH K 0 0 κ L) V)
    {R : Obs L} (hr : InBand V R) (i j : Site L) (a b : Axis) :
    mean R (σ i a) = 0 ∧ (1 < separation i j → connected R i j a b = 0) ∧
      ‖connected R i j a b‖ ≤ Real.exp (1 - (separation i j:ℝ)) := by
  have he := congrArg (· * R) (physical_flat hk hl hL hv)
  rw [mul_assoc,hr.2] at he
  exact ⟨mean_zero_flat hl hr.1 he i a,fun hd => far_zero_flat hl hr.1 he hd a b,
    clustering_flat hl hr.1 he i j a b⟩

end Paths
end Kitaev
