module

public import Chiral.HalfError

/-!
# Downward recurrence for odd moments at finite volume
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Real Set

theorem high_error {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |√(1-y) - approxHigh n y| ≤ central n := by
  obtain ⟨hu,hv⟩ := taylor_bounds hn hy
  rw [abs_of_nonpos (sub_nonpos.mpr hv),approxHigh]
  linarith only [hu,mul_le_of_le_one_right (central_nonneg n) (pow_le_one₀ hy.1 hy.2 (n := n))]

theorem smear_error (L : ℕ) [NeZero L] {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |oddMean L k - smear L n k| ≤ central n := by
  rw [radial_odd,smear]
  apply mean_error
  intro i
  rw [← mul_sub,cutoff_eval,← frac_root i,abs_mul]
  have h := high_error hn (complement_mem i)
  have ht : 0 ≤ bandSq i / 9 := div_nonneg (band_mem i).1 (by norm_num)
  rw [abs_of_nonneg (pow_nonneg ht _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht (by linarith [(band_mem i).2]))).trans h

theorem rule_error {n k : ℕ} (hn : 0 < n) (hL : n+k+2 < L) (hk : k ≤ 128) :
    |rule k (oddMean L k) (oddMean L (k+1)) (oddMean L (k+2))| ≤ 2000000*central n := by
  have hh := smear_rule n k hL
  have hu := mean_abs_le (fun i : Cell L => remaining_bound n hk i)
  have hv (j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
      |a * (oddMean L j - smear L n j)| ≤ a * central n := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (smear_error L hn j) ha
  have hp := abs_le.mp (hv k (alpha k) (by unfold alpha; positivity))
  have hq := abs_le.mp (hv (k+1) (beta k) (by unfold beta; positivity))
  have hr := abs_le.mp (hv (k+2) (gamma k) (by unfold gamma; positivity))
  have ht : alpha k + beta k + gamma k ≤ 1994000 := by
    have ha : (k:ℝ) ≤ 128 := by exact_mod_cast hk
    unfold alpha beta gamma
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := mul_le_mul_of_nonneg_right ht (central_nonneg n)
  unfold rule at hh ⊢
  rw [abs_le]
  constructor <;> linarith only [hs,hh,hp.1,hp.2,hq.1,hq.2,hr.1,hr.2,(abs_le.mp hu).1,(abs_le.mp hu).2]

set_option exponentiation.threshold 512 in
/-- Certified small residual, with no division by the energy at any momentum. -/
theorem odd_recurrence (hL : 10^430 ≤ L) {k : ℕ} (hk : k ≤ 128) :
    |rule k (oddMean L k) (oddMean L (k+1)) (oddMean L (k+2))| ≤ 1/10^200 := by
  have he : 10^420 + k + 2 < L :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hk _) _)
      ((show (10:ℕ)^420+128+2 < 10^430 by norm_num).trans_le hL)
  refine (rule_error (by norm_num) he hk).trans ?_
  have hc := central_le (10^420)
  push_cast at hc
  linarith only [hc,sq_nonneg (central (10^420)),sq_nonneg (central (10^420) - 1/10^210)]

end Defect
end Kitaev
