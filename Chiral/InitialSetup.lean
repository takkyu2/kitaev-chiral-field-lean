module

public import Chiral.InitialPrices
public import Chiral.ScalarSavings

/-!
# A single lower bound on the integer N works for all thresholds between N to the negative K and one
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {r N M m n d K : ℕ} {t u C e a b g v : ℝ}

theorem make_setup (hc : MaskCost n C) (hn : 68 ≤ n) (hk : 18+2*K ≤ n)
    (hm : n ≤ N) (hs : 64*smoothFactor C n ≤ N) (ha : 64*energyFactor n ≤ N)
    (ht : (800000:ℝ) ≤ N) (he : 0 < e) (hu : e ≤ 1) (hb : 1 ≤ (N:ℝ)^K*e) :
    Setup (startRadius N e) n N (startDepth N e) C (startThreshold N e) e ((N:ℝ)^8/e) := by
  have h₁ : 1 ≤ N := by omega
  have h₂ : (1:ℝ) ≤ N := by exact_mod_cast h₁
  have hp : 0 < (N:ℝ) := by linarith
  have h₃ : 0 < startThreshold N e := by unfold startThreshold; positivity
  refine ⟨hc,hn,hm,hm.trans (depth_bounds h₁ he hu).1,le_rfl,by positivity,
    (start_reach h₁ he hu).1,h₃,?_,he,?_,?_⟩
  · rw [startThreshold,barrier]
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (ht.trans (le_self_pow₀ h₂ (by decide))))
  · exact scalar_smooth hc.pos h₂ hk hs (start_area_pow h₁ he hu hb)
      (area_pos _).le (start_budget h₁ he hu)
  exact scalar_moment h₂ (by omega) ha he (bandwidth_pos _ h₃).le (start_energy h₁ he hu)

theorem setup_eventually (K : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ e : ℝ, 0 < e → e ≤ 1 → 1 ≤ (N:ℝ)^K*e →
    ∃ n C, Setup (startRadius N e) n N (startDepth N e) C
      (startThreshold N e) e ((N:ℝ)^8/e) := by
  let n := 68+2*K
  obtain ⟨C,hc⟩ := mask_cost_exists (show 0 < n by unfold n; omega)
  filter_upwards [Filter.eventually_ge_atTop n,
    Filter.eventually_ge_atTop ⌈64*smoothFactor C n⌉₊,
    Filter.eventually_ge_atTop ⌈64*energyFactor n⌉₊,
    Filter.eventually_ge_atTop 800000] with N hn hs ha ht
  intro e he hu hb
  exact ⟨n,C,make_setup hc (by unfold n; omega) (by unfold n; omega) hn
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hs))
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ha)) (by exact_mod_cast ht) he hu hb⟩

end Shell
end Kitaev
