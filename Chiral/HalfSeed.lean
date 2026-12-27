module

public import Chiral.Fractional

/-!
# Two high moments from a single binomial sum and two walk accumulators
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

def halfLoss (k n : ℕ) := |mulHalf k n * coeffHalf k n|

theorem half_error (k n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |target k x - approxHalf k n x| ≤ halfLoss k n := by
  have hc : 0 ≤ halfLoss k n := abs_nonneg _
  have ht : 0 ≤ target k x := mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (sqrt_nonneg _)
  have h (t : ℝ) (hy : t ∈ Icc (0:ℝ) 1) :
      |mulHalf k n * coeffHalf k n * t^n| ≤ halfLoss k n := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hy.1 n)]
    exact mul_le_of_le_one_right hc (pow_le_one₀ hy.1 hy.2)
  have h₁ := half_barrier k (f := fun y => approxHalf k n y + halfLoss k n) (by
    intro y hy
    obtain ⟨d,hd,he⟩ := half_ode k n y
    exact ⟨_,hd.add_const _,by
      linarith only [he,(abs_le.mp (h y hy)).1,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]⟩) hx
  have h₂ := half_barrier k (f := fun y => halfLoss k n - approxHalf k n y) (by
    intro y hy
    obtain ⟨d,hd,he⟩ := half_ode k n y
    exact ⟨_,hd.const_sub _,by
      linarith only [he,(abs_le.mp (h y hy)).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]⟩) hx
  rw [half_at_zero] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_nonneg hc ht]

def seed (L : ℕ) [NeZero L] (k n : ℕ) :=
  meanCell (fun i : Cell L => approxHalf k n (1-bandSq i/9))
def shiftSeed (L : ℕ) [NeZero L] (k n : ℕ) :=
  meanCell (fun i : Cell L => (1-bandSq i/9) * approxHalf k n (1-bandSq i/9))

theorem seed_error (L : ℕ) [NeZero L] (k n : ℕ) :
    |oddMean L k - seed L k n| ≤ halfLoss k n ∧
    |oddMean L (k+1) - (seed L k n - shiftSeed L k n)| ≤ halfLoss k n := by
  rw [radial_odd,radial_odd,shiftSeed,seed]
  have h (i : Cell L) := half_error k n (complement_mem i)
  simp only [target,frac_root] at h
  simp only [sub_sub_cancel] at h
  refine ⟨mean_error h,?_⟩
  conv_lhs => arg 1; rhs; rw [← mean_sub]
  apply mean_error
  intro i
  have hx : bandSq i / 9 ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [(band_mem i).1,(band_mem i).2]
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (h i))
  conv_rhs => lhs; rw [← abs_of_nonneg hx.1]
  rw [← abs_mul]
  congr 1
  ring

theorem seed_init (k : ℕ) (hL : 1 < L) :
    seed L k 0 = 1 ∧ shiftSeed L k 0 = 6/9 := by
  have he := walks_one hL
  simp only [walks,pow_one,mean_sub,mean_const] at he
  have ha (x : ℝ) : approxHalf k 0 x = 1 := by simp [approxHalf,coeffHalf]
  simp only [seed,shiftSeed,ha,mul_one,mean_const,mean_sub,div_eq_inv_mul,mean_scale]
  exact ⟨trivial,by linarith only [he]⟩

theorem seed_step (L : ℕ) [NeZero L] (k n : ℕ) :
    seed L k (n+1) = seed L k n + coeffHalf k (n+1) * walks L (n+1)/9^(n+1) ∧
    shiftSeed L k (n+1) = shiftSeed L k n + coeffHalf k (n+1) * walks L (n+2)/9^(n+2) := by
  have h (x : ℝ) : approxHalf k (n+1) (1-x/9) = approxHalf k n (1-x/9) +
      (coeffHalf k (n+1) / 9^(n+1)) * (9-x)^(n+1) := by
    rw [approxHalf,Finset.sum_range_succ,approxHalf]
    congr 1
    rw [show 1-x/9 = (9-x)/9 by ring,_root_.div_pow]
    ring
  have ht (x : ℝ) : (1-x/9)*((coeffHalf k (n+1)/9^(n+1))*(9-x)^(n+1)) =
      (coeffHalf k (n+1)/9^(n+2))*(9-x)^(n+2) := by ring
  simp only [seed,shiftSeed,h,mul_add,ht,mean_add,mean_scale,walks]
  constructor <;> ring

end Defect
end Kitaev
