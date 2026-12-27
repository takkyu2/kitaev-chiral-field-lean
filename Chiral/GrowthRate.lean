module

public import Chiral.ShellScales
public import Chiral.CoarseCost

/-!
# Summable growth bounds for the number of Taylor steps and the lattice area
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

theorem steps_growth (hn : 68 ≤ n) (j : ℕ) :
    (256:ℝ)^j * 3^j * (2^24)^j ≤ 2^n * (grow j:ℝ)^n := by
  have h : j*34 ≤ (1+j/2)*n := by
    apply le_trans _ (Nat.mul_le_mul_left (1+j/2) hn)
    omega
  rw [← mul_pow,← mul_pow,grow]
  push_cast
  rw [← mul_pow]
  calc
    _ ≤ ((2:ℝ)^34)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2:ℝ)^(j*34) := by rw [← pow_mul,mul_comm]
    _ ≤ 2^((1+j/2)*n) := pow_le_pow_right₀ (by norm_num) h
    _ = _ := by rw [pow_mul,pow_add,pow_one]

theorem order_growth (m j : ℕ) :
    (orderAt m j:ℝ) + (3:ℝ)^j ≤ ((m:ℝ)+1)*3^j := by
  have he : (grow j:ℝ) ≤ (3:ℝ)^j := by
    rw [grow]; push_cast
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) (j/2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [orderAt,Nat.cast_mul,add_mul,one_mul]
  gcongr

theorem scale_depth (t : ℝ) (d j : ℕ) :
    threshold t j * depthAt d j = (t*d)*grow j := by
  unfold threshold depthAt
  push_cast
  field_simp

theorem coarse_growth (hc : 0 ≤ C) (ht : 0 < t) (m n d j : ℕ) :
    ((60/(orderAt m j:ℝ))^n + (orderAt m j+(3:ℝ)^j)*spent C (threshold t j) n (depthAt d j)) *
      (grow j:ℝ)^n ≤ (3:ℝ)^j*((60/(m:ℝ))^n + ((m:ℝ)+1)*spent C t n d) := by
  have hh : 0 < (grow j:ℝ) := by exact_mod_cast grow_pos j
  have hv : (60/(orderAt m j:ℝ)) * grow j = 60/m := by
    rw [orderAt,Nat.cast_mul,← div_div,div_mul_cancel₀ _ hh.ne']
  have he : spent C (threshold t j) n (depthAt d j) * (grow j:ℝ)^n = spent C t n d := by
    rw [spent,scale_depth,mul_pow,← div_div,div_mul_cancel₀ _ (by positivity),spent]
  rw [add_mul,← mul_pow,hv,mul_assoc,he,mul_add,mul_left_comm (3^j:ℝ) ((m:ℝ)+1),
    ← mul_assoc ((m:ℝ)+1)]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    (mul_le_mul_of_nonneg_right (order_growth _ _) (by unfold spent; positivity))

end Shell
end Kitaev
