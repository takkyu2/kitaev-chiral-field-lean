module

public import Chiral.SmallColumn

/-!
# Locality and Taylor orders along an accelerating sequence of windows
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

def grow (j : ℕ) := 2^(j/2)
def orderAt (m j : ℕ) := m * grow j
def depthAt (d j : ℕ) := d * 8^j * grow j

theorem grow_pos (j : ℕ) : 0 < grow j := by unfold grow; positivity

theorem order_ge (m j : ℕ) : m ≤ orderAt m j := Nat.le_mul_of_pos_right _ (grow_pos _)

theorem depth_ge (d j : ℕ) : d ≤ depthAt d j :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 8^j)).trans (Nat.le_mul_of_pos_right _ (grow_pos _))

theorem order_depth (m d j : ℕ) : orderAt m j * depthAt d j ≤ m*d*16^j := by
  have he : grow j * grow j ≤ 2^j := by
    rw [grow,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 8^j*(grow j*grow j) ≤ 16^j :=
    (Nat.mul_le_mul_left _ he).trans_eq (by rw [← mul_pow]; rfl)
  exact le_trans (le_of_eq (by unfold orderAt depthAt; ring)) (Nat.mul_le_mul_left (m*d) hv)

theorem inside_shell (hr : 64*m*d ≤ r) (hm : 60 ≤ m) (j : ℕ) :
    4*depthAt d j ≤ radius r j ∧
    radius r j/2 + 2*depthAt d j ≤ radius r j ∧
    radius r j/4 + 8*orderAt m j*(2*depthAt d j) ≤ radius r j/2 := by
  have he : 64*(orderAt m j * depthAt d j) ≤ radius r j :=
    (Nat.mul_le_mul_left 64 (order_depth m d j)).trans (by
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ hr)
  have hd : depthAt d j ≤ orderAt m j*depthAt d j :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by omega : 0 < m) (order_ge _ _))
  rw [show 8*orderAt m j*(2*depthAt d j) = 16*(orderAt m j*depthAt d j) by ring]
  omega

theorem tiny_eq (j : ℕ) : tiny j = (1/64)/(2^24)^j := by
  rw [tiny,← pow_mul,mul_comm j,pow_mul,show (4096:ℝ)^2=2^24 by norm_num,div_div]

theorem threshold_le (ht : 0 ≤ t) (j : ℕ) : threshold t j ≤ t :=
  div_le_self ht (one_le_pow₀ (by norm_num))

theorem area_le (hr : s ≤ r) : area s ≤ area r := by
  unfold area; gcongr

end Shell
end Kitaev
