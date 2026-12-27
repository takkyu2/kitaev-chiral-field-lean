module

public import Chiral.SoftTransfer

/-!
# A bound on the transfer error with only scalar factors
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

theorem coarse_cost [NeZero L] (p : Cell L) (hc : 0 ≤ C)
    (ht : 0 < t) (hs : area s ≤ area r) (hl : area l ≤ area r)
    (d m n j : ℕ) :
    moveCost p t C d m n l s j ≤ 200000*area r *
      ((60/(m:ℝ))^n + (m+(3:ℝ)^j)*spent C t n d) := by
  let A := (60/(m:ℝ))^n
  let B := spent C t n d
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B spent; positivity
  have he := area_pos r
  have h₁ := (card_pins p s).trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := (card_pins p l).trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
  have hh : 0 ≤ 4*(40*A + 19980*m*B) := by positivity
  have hu : 0 ≤ 12*(3:ℝ)^j*B := by positivity
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ hh)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hu) (by norm_num : (0:ℝ) ≤ 2))).trans
  change _ ≤ 200000*area r*(A+((m:ℝ)+3^j)*B)
  linarith only [show 0 ≤ area r*A by positivity,show 0 ≤ area r*m*B by positivity,
    show 0 ≤ area r*3^j*B by positivity]

def initialCost (C t : ℝ) (r m n d : ℕ) :=
  200000*area r*((120/(m:ℝ))^n + ((m:ℝ)+1)*C*(2/(t*d))^n)

end Shell
end Kitaev
