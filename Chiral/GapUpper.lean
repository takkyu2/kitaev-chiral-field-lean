module

public import Chiral.GridBound

/-!
# Two-sided spin gap with a quantitative finite-grid error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Physical
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A P V : Op d} {a b m t : ℝ}

theorem Window.excited_bound (h : Window A P a b m)
    (hd : 4 ≤ Fintype.card d) (hs : b < a+m) (ht : b < t)
    (hv : V ≠ 0) (he : A * V = t • V) : E A 4 ≤ t := by
  obtain ⟨B,hB⟩ := eigenbasis_exists h.herm
  have hh := hB.lower h.herm 3
  change E A 4 • (1-band B) ≤ (1-band B)*A*(1-band B) at hh
  rw [h.band_eq hd hs hB] at hh
  have hn : ∃ v, V *ᵥ v ≠ 0 := by
    by_contra! hz
    exact hv (Matrix.mulVec_injective (by funext v; rw [hz,zero_mulVec]))
  obtain ⟨v,hn⟩ := hn
  have ha : A *ᵥ (V *ᵥ v) = t • (V *ᵥ v) := by
    rw [mulVec_mulVec,he,Matrix.smul_mulVec]
  have hx : (1-P) *ᵥ (V *ᵥ v) = V *ᵥ v := by
    rw [Matrix.sub_mulVec,one_mulVec,h.outside ha ht,sub_zero]
  have hu := eval_mono hh (V *ᵥ v)
  rw [eval_scalar hx,eval_compress (isHermitian_iff_isSelfAdjoint.mpr
    h.proj.one_sub.isSelfAdjoint) hx,ha,dotProduct_smul,Complex.smul_re,smul_eq_mul] at hu
  exact le_of_mul_le_mul_right hu (mass_pos hn)

end Physical

namespace Paths
open Real Bloch Physical Patch
variable {L : ℕ} [NeZero L] {K : Triple} {x y κ : ℝ} {g : Gauge L}

theorem grid_upper (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    {w : ℝ} (h : ∀ i, w ≤ 2 * bandHalf g x y κ i) :
    w ≤ bulkGap x y κ + 48*π/L := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_,posNode x y,posNode_mem hx hy,rfl⟩ ?_
  rintro _ ⟨⟨z,b⟩,hp,rfl⟩
  obtain ⟨i,hi⟩ := Grid.grid_approx (L := L) hp.1 (twist_norm g false)
  obtain ⟨j,hj⟩ := Grid.grid_approx (L := L) hp.2 (twist_norm g true)
  have he := (abs_le.mp (delta_lipschitz hx hy hk (eigenphase_unit g false i)
    hp.2 (eigenphase g true j) z)).2
  change ‖eigenphase g false i-z‖ ≤ _ at hi
  change ‖eigenphase g true j-b‖ ≤ _ at hj
  have hh := h (i,j)
  dsimp only [bandHalf] at hh
  dsimp only at he ⊢
  rw [div_eq_mul_inv] at hi hj ⊢
  linarith only [he,hh,hi,hj]

theorem spin_fourth_mode (hz : 0 < K 2) (hx : Near (K 0/K 2)) (hy : Near (K 1/K 2))
    (hk : κ/K 2 ≠ 0) (hm : |κ/K 2| ≤ maxMass 80) (hl : Even L) (hL : sizeCut K κ ≤ L)
    (ha : Live g) (hg : nflux g = 0) (hp : periodic g)
    {P : Obs L} (hw : Window (spinH K 0 0 κ L) P (spinLow K κ L) (spinHigh K κ L) (spinMass K κ))
    (hs : spinHigh K κ L < spinLow K κ L + spinMass K κ) (i : Cell L) :
    E (spinH K 0 0 κ L) 4 ≤ spinHigh K κ L + K 2 * (2*bandHalf g (K 0/K 2) (K 1/K 2) (κ/K 2) i) := by
  let d := bandHalf g (K 0/K 2) (K 1/K 2) (κ/K 2) i
  let v := loopEnergy g (K 0/K 2) (K 1/K 2) (κ/K 2)
  have h32 : 32 ≤ L := le_trans (by norm_num : 32 ≤ (2:ℕ)^246) (threshold_size hL)
  have hv := flat_interval h32 hg hx hy hk hm
  have hf : spinLow K κ L ≤ K 2 * v := mul_le_mul_of_nonneg_left hv.1 hz.le
  have hh : K 2 * v ≤ spinHigh K κ L := mul_le_mul_of_nonneg_left hv.2 hz.le
  have hd := gap_le (p := (eigenphase g false i.1,eigenphase g true i.2))
    ⟨eigenphase_unit _ _ _,eigenphase_unit _ _ _⟩ (K 0/K 2) (K 1/K 2) (κ/K 2)
  have ht : spinMass K κ ≤ K 2 * (2*d) := mul_le_mul_of_nonneg_left hd hz.le
  obtain ⟨V,-,hn,he⟩ := one_spin_mode (size_ge hL) hl hg hp ha hx hy hk i
  have he' : spinH K 0 0 κ L * V = (K 2 * (v+2*d)) • V := by
    rw [scale_exact K hz,Matrix.smul_mul,he,smul_smul]
  have hu : spinHigh K κ L < K 2 * (v+2*d) := by linarith only [hs,hf,ht]
  apply (hw.excited_bound (size_dim hL) hs hu hn he').trans
  rw [mul_add]
  exact add_le_add hh le_rfl

theorem physical_gap_error (hk : explicitRegime K κ) (hl : Even L) (hL : sizeCut K κ ≤ L) :
    let A := spinH K 0 0 κ L
    |(E A 4 - E A 3) - spinMass K κ| ≤ spinWidth K κ L + K 2 * (48*π/L) := by
  have hs : spinHigh K κ L < spinLow K κ L + spinMass K κ := by
    linarith only [width_eq K κ L,width_gap hk hL,(size_rate hk).2]
  obtain ⟨P,hw,_⟩ := scaled_window hk hl hL
  obtain ⟨_,hm,_,hlo,_⟩ := physical_levels hk hl hL
  obtain ⟨g,ha,hg,hp⟩ := periodic_live (size_ge hL) hl
  obtain ⟨hz,hx,hy,hκ,hk⟩ := hk
  have he := div_ne_zero hκ hz.ne'
  have hu := spin_fourth_mode hz hx hy he hk hl hL ha hg hp hw hs
  let A := spinH K 0 0 κ L
  have hv := grid_upper (g := g) hx hy (hk.trans (maxMass_le _))
    (w := (E A 4 - spinHigh K κ L) / K 2) (fun i => by
      rw [div_le_iff₀ hz,mul_comm]
      exact sub_le_iff_le_add'.mpr (hu i))
  rw [div_le_iff₀ hz,mul_comm, mul_add,← spinMass] at hv
  have ht := (hw.first hm.le).trans (E_mono hw.herm (by decide : 0 < 1) (by decide : 1 ≤ 3)
    (by have := size_dim hL; omega))
  dsimp only [A] at hv ⊢
  have hl' : 0 ≤ K 2 * (48*π/L) := by positivity
  rw [abs_le]
  constructor <;> linarith only [hlo,hv,ht,width_eq K κ L,hl']

end Paths
end Kitaev
