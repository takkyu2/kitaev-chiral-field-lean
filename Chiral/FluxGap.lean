module

public import Chiral.Average

/-!
# An explicit size-independent cost per negative face on the original even torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


open Real Grid

variable {x y κ : ℝ} {p K F : ℕ}

theorem dyadic_scale {L : ℕ} (hL : 2^(3*p+6) ≤ L) :
    ∃ K : ℕ, 3*p ≤ K ∧ 2*radius K < L ∧ L ≤ 128*2^K := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hL
  have hl : L ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hL)
  let K := Nat.log 2 L - 6
  have he : Nat.log 2 L = K+6 := by unfold K; omega
  have hl' := Nat.pow_log_le_self 2 hl
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  rw [he,pow_add] at hl'
  rw [he,pow_succ,pow_add] at hu
  refine ⟨K,by omega,?_,by omega⟩
  rw [radius,pow_add]
  have : 0 < 2^K := by positivity
  omega

def maxMass (p : ℕ) : ℝ := 1 / (84*((2:ℝ)^p)^6)

theorem maxMass_pos (p : ℕ) : 0 < maxMass p := by unfold maxMass; positivity

theorem maxMass_le (p : ℕ) : maxMass p ≤ 1 := by
  unfold maxMass
  have h := one_le_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := p)) (n := 6)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem near_scale (hk : |κ| ≤ maxMass p) (hK : 3*p ≤ K) :
    nearCost κ K ≤ 34/((2:ℝ)^p)^3 := by
  have hs : √(84*|κ|) ≤ 1/((2:ℝ)^p)^3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left hk (by norm_num))
      (le_of_eq (by unfold maxMass; field_simp))
  have he : ((2:ℝ)^p)^3 ≤ (2:ℝ)^K := by
    rw [← pow_mul,mul_comm p]
    exact pow_le_pow_right₀ (by norm_num) hK
  unfold nearCost
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) he)) ?_
  exact le_of_eq (by ring)

theorem error_small {L : ℕ} (hp : 80 ≤ p) (hk : |κ| ≤ maxMass p)
    (hK : 3*p ≤ K) (hL : L ≤ 128*2^K) (hF : 1 ≤ F) :
    errorBudget κ p K L F ≤ (F:ℝ) / 400000 := by
  let q := (2:ℝ)^p
  let H := (2:ℝ)^K
  have hq : 0 < q := by unfold q; positivity
  have hq' : (2:ℝ)^80 ≤ q := pow_le_pow_right₀ (by norm_num) hp
  have hH : q ≤ H := pow_le_pow_right₀ (by norm_num) (show p ≤ K by omega)
  have hH' := hq.trans_le hH
  have hA := patch_cost_pos
  have hl : (L:ℝ) ≤ 128*H := by unfold H; exact_mod_cast hL
  have hf : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hb : 2*(L:ℝ)^2*decay patchCost K ≤ 32768*patchCost/q*F := by
    calc
      _ ≤ 2*(128*H)^2*(patchCost/H^3) := by unfold decay H; gcongr
      _ = 32768*patchCost/H := by field_simp; ring
      _ ≤ 32768*patchCost/q := div_le_div_of_nonneg_left (by positivity) hq hH
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hf
  have hr : (radius p:ℝ) = q*16 := by
    unfold radius q
    push_cast
    rw [pow_add]
    norm_num
  have hc : nearCost κ K * (2*(2*(radius p:ℝ))^2) ≤ 69632/q := by
    rw [hr]
    refine le_trans (mul_le_mul_of_nonneg_right (near_scale hk hK) (by positivity)) ?_
    change 34/q^3 * (2*(2*(q*16))^2) ≤ 69632/q
    exact le_of_eq (by field_simp; ring)
  have hh : (49152*patchCost+69632) / q ≤ 1/200000 := by
    rw [div_le_iff₀ hq]
    unfold patchCost diracCost
    norm_num at hq' ⊢
    linarith
  unfold errorBudget
  refine le_trans (div_le_div_of_nonneg_right (add_le_add hb
    (mul_le_mul_of_nonneg_right (add_le_add_right hc (tailCost patchCost p))
      (Nat.cast_nonneg F))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  unfold tailCost
  change (32768*patchCost/q*F + (16384*patchCost/q+69632/q)*F)/2 ≤ (F:ℝ)/400000
  calc
    _ = ((49152*patchCost+69632)/q)*F/2 := by ring
    _ ≤ 1/200000*(F:ℝ)/2 := by gcongr
    _ = _ := by ring

theorem leading_cost (hx : Near x) (hy : Near y) (F : ℕ) :
    (F:ℝ) / 200000 ≤ x^2*y^2*(F:ℝ) / (6480 * π * (6/5)^5) := by
  rw [le_div_iff₀ (by positivity)]
  have h (z : ℝ) (hz : Near z) : (4/5:ℝ)^2 ≤ z^2 :=
    pow_le_pow_left₀ (by norm_num) hz.1 _
  calc
    _ ≤ (F:ℝ) / 200000 * (6480 * 4 * (6/5)^5) := by gcongr; exact pi_lt_four.le
    _ ≤ (4/5:ℝ)^2 * (4/5:ℝ)^2 * (F:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) F]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (h x hx) (h y hy)
      (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)

/-- All link configurations on an actual torus. No parity projection here. -/
theorem flux_cost (hx : Near x) (hy : Near y) (hk : |κ| ≤ maxMass 80)
    (hL : 2^(3*80+6) ≤ L) (u v : Cell L → Bool) (hf : 1 ≤ negativeFaces u v) :
    (negativeFaces u v : ℝ) / 400000 ≤
    energy x y κ (signedShift ex u) (signedShift ey v) -
      energy x y κ (signedShift ex (blank L)) (signedShift ey (blank L)) := by
  obtain ⟨K,hK,hl,hu⟩ := dyadic_scale (p := 80) hL
  refine le_trans ?_ (finite_estimate hx hy (hk.trans (maxMass_le 80)) hl
    (show 80 ≤ K by omega) u v)
  linarith only [leading_cost hx hy (negativeFaces u v),error_small le_rfl hk hK hu hf]

end Patch
end Kitaev
