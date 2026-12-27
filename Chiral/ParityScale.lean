module

public import Chiral.ShellScales

/-!
# Larger volumes suppress the influence of the auxiliary parity reversal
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

def paritySize (r : ℕ) (t g : ℝ) := 256*area r*(8*t/g)^11

theorem scale_parity [NeZero L] (hg : 0 < g) (hs : s ≤ radius r j)
    (hL : paritySize r t g ≤ L) (ha : g < 8*threshold t j) :
    interference L s ≤ tiny j := by
  have he : (8:ℝ)^j ≤ 8*t/g := by
    apply (le_div_iff₀ hg).mpr
    rw [mul_comm]
    rw [threshold,← mul_div_assoc] at ha
    exact ((lt_div_iff₀ (by positivity : 0 < (8:ℝ)^j)).mp ha).le
  have hu : (256:ℝ)^j*(2^24)^j ≤ (8*t/g)^11 := by
    rw [← mul_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) he 11)
    rw [← pow_mul,mul_comm j,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hv := (area_le hs).trans (radius_area _ _)
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [interference,tiny_eq]
  have hi := area_pos r
  apply (div_le_iff₀ hl).mpr
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 1/64))
  unfold paritySize
  linarith only [mul_le_mul_of_nonneg_left hu hi.le]

end Shell
end Kitaev
