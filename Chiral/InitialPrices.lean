module

public import Chiral.InitialRadius

/-!
# Energy, locality and form costs for explicit shell parameters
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

theorem start_energy (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) :
    e⁻¹*bandwidth (startRadius N e) (startThreshold N e) ≤ 10^22/N := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have ht : 0 < startThreshold N e := by unfold startThreshold; positivity
  have hv := (start_area hn he hu)
  rw [bandwidth]
  calc
    _ ≤ e⁻¹*((1+2*(10^6*((N:ℝ)^8/e)^2)*amplitude (startThreshold N e)^2)*
          (16*startThreshold N e)) := by gcongr
    _ = 16/(N:ℝ)^6 + (32*10^6*3000000^2)/(N:ℝ)^2 := by
      unfold amplitude startThreshold
      field_simp
      ring
    _ ≤ 16/(N:ℝ) + (32*10^6*3000000^2)/N := by
      gcongr <;> exact le_self_pow₀ hn' (by decide)
    _ ≤ _ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hp.le

theorem start_area_pow (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) (hb : 1 ≤ (N:ℝ)^K*e) :
    area (startRadius N e) ≤ 10^6*(N:ℝ)^(16+2*K) := by
  apply (start_area hn he hu).trans
  have hh : (N:ℝ)^8/e ≤ (N:ℝ)^8*N^K := by
    rw [div_le_iff₀ he,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hb
  rw [show 16+2*K = (8+K)*2 by omega,pow_mul,pow_add]
  gcongr

theorem start_budget (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) :
    (N:ℝ) ≤ startThreshold N e * startDepth N e := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [startThreshold]
  apply le_trans _ (mul_le_mul_of_nonneg_left (depth_bounds hn he hu).2.1
    (by positivity : 0 ≤ e/(N:ℝ)^6))
  exact le_of_eq (by field_simp)

theorem start_coeff (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) (ha : 0 ≤ a) :
    coeff a (startRadius N e) (startThreshold N e) ≤ 10^12*a*N^22/e^3 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs := (start_reach hn he hu).2
  rw [coeff,startThreshold]
  apply le_trans (b := a*(128*(256*((N:ℝ)^8/e))^2/(e/(N:ℝ)^6))*16385) (by gcongr)
  field_simp
  linarith [show 0 ≤ a*(N:ℝ)^22 by positivity]

end Shell
end Kitaev
