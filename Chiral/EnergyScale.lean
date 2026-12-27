module

public import Chiral.ShellScales

/-!
# Summable moment errors from the cubic dependence on the frequency
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {r s j m n d l L : ℕ} {t u C e a b g : ℝ}

theorem scale_bandwidth (ht : 0 < t) (hl : l ≤ radius r j) :
    bandwidth l (threshold t j) ≤ bandwidth r t/2^j := by
  have h₁ := (area_le hl).trans (radius_area _ _)
  have h₂ : 1 + 2*area l*(amplitude (threshold t j))^2 ≤
      (1+2*area r*(amplitude t)^2)*4^j := by
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (amplitude (threshold t j)))
    have hh : 2*(area r*256^j)*(amplitude (threshold t j))^2 =
        2*area r*amplitude t^2 * 4^j := by
      unfold amplitude threshold
      rw [show (256:ℝ)=4*8^2 by norm_num,mul_pow,← pow_mul,mul_comm 2 j,pow_mul]
      field_simp
    rw [hh] at hv
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by norm_num)) hv
  have ht' := threshold_pos ht j
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 16*threshold t j)).trans_eq
  rw [bandwidth,threshold,show (8:ℝ)=4*2 by norm_num,mul_pow]
  field_simp

theorem scale_moment (ht : 0 < t) (he : 0 < e) (hl : l ≤ radius r j)
    (hn : 24 ≤ n) (h : momentError n (bandwidth r t) e ≤ 1/64) :
    momentError n (bandwidth l (threshold t j)) e ≤ tiny j := by
  have hu := scale_bandwidth ht hl
  have hb := bandwidth_pos l (threshold_pos ht j)
  have hf := moment_pos n
  have hv : momentError n (bandwidth l (threshold t j)) e ≤
      momentError n (bandwidth r t/2^j) e := by
    unfold momentError
    gcongr
  apply hv.trans
  rw [momentError,← mul_div_assoc,div_pow,← mul_div_assoc,← momentError,← pow_mul,
    mul_comm j,pow_mul,tiny_eq]
  have hw := momentError_nn n (bandwidth_pos r ht).le he.le
  gcongr; norm_num

end Shell
end Kitaev
