module

public import Chiral.ShiftWalk

/-!
# Taylor coefficients and upper and lower polynomials for the square root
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
variable {x : ℝ} {n : ℕ}

def central (n : ℕ) := (n.centralBinom : ℝ) / 4^n

theorem central_nonneg (n : ℕ) : 0 ≤ central n := by unfold central; positivity

theorem central_zero : central 0 = 1 := by norm_num [central]

theorem central_step (n : ℕ) :
    2*(n+1:ℝ)*central (n+1) = (2*n+1)*central n := by
  have hh : (n+1:ℝ)*((n+1).centralBinom:ℝ) = 2*(2*n+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [central,central,pow_succ]
  field_simp
  linarith only [hh]

theorem central_le (n : ℕ) : (n+1:ℝ)*central n ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [central_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      _ ≤ (n+1:ℝ)*central n ^ 2 := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*(n+1:ℝ))^2 by positivity)
        have he := congrArg (· ^ 2) (central_step n)
        linarith only [show (2*(n+1:ℝ))^2*((n+1+1)*central (n+1)^2) =
          (n+1+1)*((2*(n+1:ℝ)*central (n+1))^2) by ring,
          congrArg ((n+1+1:ℝ) * ·) he,
          mul_nonneg (by positivity : (0:ℝ) ≤ 3*n+2) (sq_nonneg (central n))]
      _ ≤ _ := ih

def seriesN (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, central i * x^i
def approxLow (n : ℕ) (x : ℝ) := (1-x) * seriesN n x
def approxHigh (n : ℕ) (x : ℝ) := approxLow n x + central n*x^n

theorem seriesN_next (n : ℕ) (x : ℝ) :
    seriesN (n+1) x = seriesN n x + central n*x^n := Finset.sum_range_succ _ _

theorem high_next (n : ℕ) (x : ℝ) : approxHigh (n+1) x =
    approxHigh n x + (central (n+1) - central n)*x^(n+1) := by
  rw [approxHigh,approxHigh,approxLow,approxLow,seriesN_next,pow_succ]; ring

theorem high_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (approxHigh n) (-(seriesN n x)/2) x := by
  induction n with
  | zero =>
    have he : approxHigh 0 = fun _ => 1 := by ext; simp [approxHigh,approxLow,seriesN,central_zero]
    simpa [he,seriesN] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have hd := ih.add (((hasDerivAt_id' x).pow (n+1)).const_mul (central (n+1)-central n))
    rw [seriesN_next]
    convert hd using 1
    · ext y; exact high_next n y
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one]
    linear_combination -(x^n)/2 * central_step n

theorem low_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (approxLow n) (-(seriesN n x)/2 - central n * (n*x^(n-1))) x := by
  have he := (high_deriv n x).sub (((hasDerivAt_id' x).pow n).const_mul (central n))
  convert he using 1
  · ext y
    simp [approxHigh]
  simp

end Defect
end Kitaev
