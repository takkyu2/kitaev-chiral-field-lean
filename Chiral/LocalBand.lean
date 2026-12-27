module

public import Chiral.LocalSum
public import Chiral.Explicit

/-!
# Exponential local indistinguishability in the explicit chiral spin band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Real Majorana FluxBound Bloch Patch Physical

variable {L : ℕ} [NeZero L] {x y κ : ℝ} {K : Triple}

def prefactor (c : ℝ) := 48 * (10/c)^5

theorem absorb_fifth {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    48 * t^5 * exp (-(c*t)) ≤ prefactor c * exp (-(c/2*t)) := by
  have he : t ≤ 10/c * exp (c*t/10) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [add_one_le_exp (c*t/10)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht he 5) (by norm_num : (0:ℝ) ≤ 48)) (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_nat_mul,prefactor,← mul_assoc,mul_assoc,← exp_add]
  exact le_of_eq (by push_cast; ring_nf)

omit [NeZero L] in
theorem local_error (hL : 32 ≤ L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    localError L x y κ (L/16) ≤ prefactor (rate x y κ) * exp (-(rate x y κ / 2 * L)) := by
  refine le_trans ?_ (absorb_fifth (rate_pos hx hy hk) (Nat.cast_nonneg L))
  have ht : 2 * ((L/16:ℕ):ℝ)+1 ≤ L := by exact_mod_cast (show 2*(L/16)+1 ≤ L by omega)
  have hv : (L:ℝ) ≤ 32 * ((L/16:ℕ):ℝ) := by exact_mod_cast (show L ≤ 32*(L/16) by omega)
  have he : -(bulkGap x y κ / 32)^2 * ((L/16:ℕ):ℝ) ≤ -(rate x y κ * L) := by
    rw [rate]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (bulkGap x y κ / 32))]
  rw [localError,SignApprox.err,← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr he) (exp_pos _).le (by positivity)
  calc
    _ ≤ 12 * (2*(L:ℝ)^2)^2 * L := by gcongr
    _ = _ := by ring

def spinLocal (K : Triple) (κ : ℝ) (L : ℕ) :=
  prefactor (spinRate K κ) * exp (-(spinRate K κ / 2 * L))

theorem local_geometry (hL : 32 ≤ L) (i : Site L) :
    Corner i (L/2-1) (far i.1) ∧ L/8 + (L/16*4+2) ≤ L/2-1 :=
  ⟨far_corner (by omega) (by omega) _,by omega⟩

theorem physical_local (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L)
    {V : Frame (Space L)} (hv : Diagonalizes (spinH K 0 0 κ L) V)
    {i : Site L} {X : Obs L} (ho : Local i (L/8) X) :
    ∃ c : ℂ, ‖band V * X * band V - c • band V‖ ≤ spinLocal K κ L * ‖X‖ := by
  have ha : spinHigh K κ L < spinLow K κ L + spinMass K κ := by
    linarith only [width_eq K κ L,width_gap hk hL,(size_rate hk).2]
  have hs := size_ge hL
  have ht := size_dim hL
  obtain ⟨hz,hx,hy,hκ,hm⟩ := hk
  have he := div_ne_zero hκ hz.ne'
  have h32 : 32 ≤ L := le_trans (by norm_num : 32 ≤ (2:ℕ)^246) (threshold_size hL)
  choose P hP using sector_slice (threshold_size hL) hl hx hy he hm
  have hw : Window (exactH L (K 0/K 2) (K 1/K 2) (κ/K 2)) (∑ g, P g)
      (low L (K 0/K 2) (K 1/K 2) (κ/K 2)) (high L (K 0/K 2) (K 1/K 2) (κ/K 2))
      (bulkGap (K 0/K 2) (K 1/K 2) (κ/K 2)) :=
    ⟨spinH_hermitian hs _ _ _ _,slices_project hP,slices_rank hs hl hP,
      slices_comm hs hP,slices_lower hP,slices_upper hP⟩
  rw [scale_exact K hz] at hv
  rw [(hw.scale hz).band_eq ht ha hv]
  obtain ⟨hp,hn⟩ := local_geometry h32 i
  obtain ⟨c,hc⟩ := local_slices hP hs hl hx hy he hm hp hn ho
  exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right (local_error h32 hx hy he) (norm_nonneg _))⟩

theorem physical_local_states (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L)
    {V : Frame (Space L)} (hv : Diagonalizes (spinH K 0 0 κ L) V)
    {R S X : Obs L} (hr : InBand V R) (hs : InBand V S) {i : Site L}
    (ho : Local i (L/8) X) :
    ‖mean R X - mean S X‖ ≤ 2 * (spinLocal K κ L * ‖X‖) := by
  obtain ⟨c,hc⟩ := physical_local hk hl hL hv ho
  obtain ⟨P,hP,_⟩ := scaled_window hk hl hL
  have hh : spinHigh K κ L < spinLow K κ L + spinMass K κ := by
    linarith only [width_eq K κ L,width_gap hk hL,(size_rate hk).2]
  have hp : IsStarProjection (band V) := by
    rw [hP.band_eq (size_dim hL) hh hv]
    exact hP.proj
  exact compress_compare hp hr.1 hr.2 hs.1 hs.2 hc

end Paths
end Kitaev
