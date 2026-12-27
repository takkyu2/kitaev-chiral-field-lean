module

public import Chiral.AllSoft
public import Chiral.Length

/-!
# Paying for all spatial shells with one power of the initial mask error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

open Scale

def price (c t : ℝ) (r m w n : ℕ) :=
  10^6*((r:ℝ)+1)^2*((60/(m:ℝ))^n + (m+1)*spent c t n w)

theorem price_nn (hc : 0 ≤ c) (ht : 0 < t) (r m w n : ℕ) :
    0 ≤ price c t r m w n := by unfold price spent; positivity

theorem price_bound (hc : 0 ≤ c) (ht : 0 < t) (p : Cell L) (hs : s ≤ r) (m w n : ℕ) :
    awayCost p s r m n (spent c t n w) ≤ price c t r m w n := by
  let A := (60/(m:ℝ))^n
  let H := spent c t n w
  have ha : 0 ≤ A := by unfold A; positivity
  have hh : 0 ≤ H := by unfold H spent; positivity
  have hu : ((pins p s).card:ℝ) ≤ 8*((r:ℝ)+1)^2 := by
    apply (card_pins p s).trans
    rw [area,← mul_assoc,show (2:ℝ)*4 = 8 by norm_num]; gcongr
  have hv : ((pins p r).card:ℝ) ≤ 8*((r:ℝ)+1)^2 := (card_pins p r).trans_eq (by unfold area; ring)
  unfold awayCost cropCost waveCost price
  have he : 0 ≤ 4*(4*A+27*m*(60*H)) := by positivity
  apply (add_le_add (mul_le_mul_of_nonneg_right hu he)
    (mul_le_mul_of_nonneg_left (mul_le_mul (show Real.pi/2 ≤ 2 by linarith [Real.pi_lt_four])
      (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2:ℝ)*(2*H))) (by positivity)
      (by norm_num)) (by norm_num : (0:ℝ) ≤ 2))).trans
  change _ ≤ 10^6*((r:ℝ)+1)^2*(A + (m+1)*H)
  linarith only [show 0 ≤ ((r:ℝ)+1)^2*A by positivity,
    show 0 ≤ ((r:ℝ)+1)^2*H by positivity,show 0 ≤ ((r:ℝ)+1)^2*m*H by positivity]

def grow (m j : ℕ) := m*2^j
def reach (r j : ℕ) := r*4^j

theorem scale_price (hc : 0 ≤ c) (ht : 0 < t) (r m w j : ℕ) (hn : 2*l+6 ≤ n) :
    price c t (reach r j) (grow m j) (grow w j) n ≤ price c t r m w n * fade l j := by
  let z : ℝ := 2^j
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hz' : 0 < z := by linarith
  have he : (4:ℝ)^j = z^2 := by rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
  have hv : (reach r j:ℝ)+1 ≤ ((r:ℝ)+1)*z^2 := by
    unfold reach; push_cast; rw [he]; linarith [one_le_pow₀ hz (n := 2)]
  have hw : (grow m j:ℝ)+1 ≤ ((m:ℝ)+1)*z := by unfold grow; push_cast; change (m:ℝ)*z+1 ≤ _; linarith
  have hh : spent c t n (grow w j) = spent c t n w / z^n := by
    unfold spent grow; push_cast; rw [← mul_assoc,mul_pow,← div_div]
  have hk : (60/(grow m j:ℝ))^n = (60/(m:ℝ))^n / z^n := by
    unfold grow; push_cast; rw [← div_pow,div_div]
  have hu : z^5/z^n ≤ fade l j := by
    rw [fade,he,one_div,inv_pow,← one_div,div_div]
    change z^5/z^n ≤ 1/(z*(z^2)^l)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul z 2 l,← mul_assoc,
      ← pow_succ z 5,← pow_add z,show 5+1+2*l=2*l+6 by omega]
    exact pow_le_pow_right₀ hz hn
  rw [price,hh,hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (price_nn hc ht r m w n))
  have hn' : 0 ≤ spent c t n w := by unfold spent; positivity
  apply le_trans (b := 10^6*(((r:ℝ)+1)*z^2)^2*
    (z*((60/(m:ℝ))^n/z^n) + ((m:ℝ)+1)*z*(spent c t n w/z^n)))
  · gcongr
    exact le_mul_of_one_le_left (by positivity) hz
  exact le_of_eq (by unfold price; ring)

theorem away_fade (hc : 0 ≤ c) (ht : 0 < t) (p : Cell L) (j : ℕ) (hn : 2*l+6 ≤ n)
    (hs : s ≤ reach r j) (hx : price c t r m w n * ‖X‖ ≤ a) :
    awayCost p s (reach r j) (grow m j) n (spent c t n (grow w j)) * ‖X‖ ≤ a * fade l j := by
  have hv := (price_bound hc ht p hs (grow m j) (grow w j) n).trans (scale_price hc ht r m w j hn)
  apply (mul_le_mul_of_nonneg_right hv (norm_nonneg X)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hx (fade_pos _ _).le

theorem crop_fade (hc : 0 ≤ c) (ht : 0 < t) (p : Cell L) (j : ℕ) (hn : 2*l+6 ≤ n)
    (hs : s ≤ reach r j) (hx : price c t r m w n * ‖X‖ ≤ a) :
    cropCost p s (grow m j) n (spent c t n (grow w j)) * ‖X‖ ≤ a * fade l j := by
  apply le_trans _ (away_fade hc ht p j hn hs hx)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold spent; positivity)) (norm_nonneg X)

end Soft
end Kitaev
