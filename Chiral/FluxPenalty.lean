module

public import Chiral.GapLimit

/-!
# A flux penalty uniform through zero chirality
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Real FluxBound Bloch Patch Grid
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ : ℝ} {g : Gauge L}

def slack (L : ℕ) := (16 * diracCost * 128^3) / L
def barrier : ℝ := 1 / 800000

theorem barrier_pos : 0 < barrier := by norm_num [barrier]

omit [NeZero L] in
theorem slack_nn (L : ℕ) : 0 ≤ slack L := by unfold slack diracCost; positivity

omit [NeZero L] in
theorem slack_le (hL : 2^246 ≤ L) : slack L ≤ barrier := by
  have he : (2:ℝ)^246 ≤ L := by exact_mod_cast hL
  unfold slack barrier diracCost
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) he)]
  linarith only [he]

theorem torus_flat (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y) (hm : |κ| ≤ 1)
    (hg : nflux g = 0) :
    |loopEnergy g x y κ - refEnergy L x y κ| ≤ slack L := by
  let u := fun i => g (i,false)
  let v := fun i => g (i,true)
  have hu := (flat_iff u v).mpr hg
  obtain ⟨k,-,hr,hk⟩ := dyadic_scale (p := 80) hL
  have h (c : Point L) := far_twist (u := u) (v := v) hx hy hm
    (norm_one (α := ℂ)) (norm_one (α := ℂ)) hr c (fun _ _ _ _ => hu _)
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c))
  rw [Finset.sum_sub_distrib,sum_site,sum_site,← mul_sub,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  simp only [vac,one_smul,Point,Cell,Fintype.card_sum,Fintype.card_prod,ZMod.card,
    Nat.cast_add,Nat.cast_mul] at hh
  have ht : (L:ℝ) ≤ 128 * (2:ℝ)^k := by exact_mod_cast hk
  have he : (L:ℝ)^2 * (16 * diracCost / ((2:ℝ)^k)^3) ≤ slack L := by
    have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    unfold slack
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hl]
    have hu := pow_le_pow_left₀ hl.le ht 3
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 16 * diracCost by unfold diracCost; positivity)]
  apply le_trans _ he
  change 2 * |loopEnergy g x y κ - refEnergy L x y κ| ≤
    ((L:ℝ)*L + L*L) * (16*diracCost/((2:ℝ)^k)^3) at hh
  linarith only [hh]

theorem flux_sector_penalty (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (g : Gauge L) :
    refEnergy L x y κ - slack L + (2*barrier)*(nflux g:ℝ) ≤ loopEnergy g x y κ := by
  by_cases hg : nflux g = 0
  · have he := (abs_le.mp (torus_flat hL hx hy (hm.trans (maxMass_le _)) hg)).1
    rw [hg,Nat.cast_zero]
    linarith
  have hu : (nflux g:ℝ)/400000 ≤ loopEnergy g x y κ - refEnergy L x y κ :=
    flux_cost hx hy hm hL (fun i => g (i,false)) (fun i => g (i,true)) (Nat.one_le_iff_ne_zero.mpr hg)
  unfold barrier
  linarith only [hu,slack_nn L]

theorem flux_weight (hL : 2 ≤ L) :
    ∑ g : Gauge L, (nflux g:ℝ) • sector g = F L := by
  rw [← pot_F hL]
  rfl

theorem flux_penalty (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) :
    (refEnergy L x y κ - slack L) • (1:Obs L) + (2*barrier) • F L ≤ exactH L x y κ := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hv (g : Gauge L) := (smul_le_smul_of_nonneg_right (flux_sector_penalty hL hx hy hm g)
    (sector_proj g).nonneg).trans (sector_lower hs g x y κ)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hv g)
  simp_rw [add_smul,mul_smul (2*barrier)] at he
  rwa [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,flux_weight hs,
    ← Finset.mul_sum,show ∑ g : Gauge L, sector g = 1 from (loop_checks _).joint_sum,mul_one] at he

theorem flux_coercive (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) :
    (refEnergy L x y κ - slack L) • (1:Obs L) + (4*barrier) • (1-flat L) ≤ exactH L x y κ := by
  apply le_trans _ (flux_penalty hL hx hy hm)
  apply add_le_add le_rfl
  have he := smul_le_smul_of_nonneg_left (F_lower hl) (by linarith [barrier_pos] : 0 ≤ 2*barrier)
  rwa [smul_smul,show 2*barrier*2 = 4*barrier by ring] at he

end Paths
end Kitaev
