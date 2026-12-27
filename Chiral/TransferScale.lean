module

public import Chiral.GrowthRate

/-!
# Controlling every rotation cost by a single condition on the initial scale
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

theorem initial_scale (C t : ℝ) (r m n d : ℕ) :
    200000*area r*((60/(m:ℝ))^n + ((m:ℝ)+1)*spent C t n d)*2^n =
      initialCost C t r m n d := by
  rw [initialCost,spent,show (120:ℝ)/m = (60/(m:ℝ))*2 by ring,
    mul_pow (60/(m:ℝ)) 2,div_pow (2:ℝ) (t*d)]
  ring

theorem scaled_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hv : a ≤ b*256^j) (hh : t*(grow j:ℝ)^n ≤ 3^j*C) (hn : 68 ≤ n) :
    a*t*(2^24)^j ≤ b*C*2^n := by
  have hg : 0 < (grow j:ℝ) := by exact_mod_cast grow_pos j
  apply le_of_mul_le_mul_right _ (pow_pos hg n)
  calc
    _ = a*(t*(grow j:ℝ)^n)*(2^24)^j := by ring
    _ ≤ b*256^j*(3^j*C)*(2^24)^j := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hh ha).trans (mul_le_mul_of_nonneg_right hv (by positivity))
    _ = b*C*(256^j*3^j*(2^24)^j) := by ring
    _ ≤ b*C*(2^n*(grow j:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (steps_growth hn j) (mul_nonneg hb hc)
    _ = _ := by ring

theorem scale_move [NeZero L] (p : Cell L) (hc : 0 ≤ C) (ht : 0 < t)
    (hn : 68 ≤ n) (h : initialCost C t r m n d ≤ 1/64)
    (hs : s ≤ radius r j) (hl : l ≤ radius r j) :
    moveCost p (threshold t j) C (depthAt d j) (orderAt m j) n l s j ≤ tiny j := by
  apply (coarse_cost p hc (threshold_pos ht j) (area_le hs) (area_le hl) _ _ _ _).trans
  rw [tiny_eq,le_div_iff₀ (by positivity)]
  have he := area_pos r
  have hv := area_pos (radius r j)
  have hw := scaled_cost (j := j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 200000) hv.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 200000) he.le)
    (by unfold spent; positivity : 0 ≤ (60/(m:ℝ))^n + ((m:ℝ)+1)*spent C t n d)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (radius_area r j) (by norm_num))
    (coarse_growth hc ht m n d j) hn
  rw [initial_scale] at hw
  exact hw.trans h

end Shell
end Kitaev
