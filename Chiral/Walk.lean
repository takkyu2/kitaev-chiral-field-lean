module

public import Chiral.BandMoment

/-!
# Creative telescoping for the honeycomb walk counts
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

def summand (n j : ℕ) := (n.choose j : ℝ)^2 * (j.centralBinom : ℝ)
def boundary (n j : ℕ) := (j:ℝ)^3 * (3*j - 4*n) * summand n j

theorem choose_down (n j : ℕ) :
    (n.choose j:ℝ)*(n+1) = ((n+1).choose j:ℝ)*((n:ℝ)+1-j) := by
  by_cases hj : j ≤ n+1
  · have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n j)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj] using hh
  simp [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.choose_eq_zero_of_lt (by omega : n+1 < j)]

theorem choose_across (n j : ℕ) :
    (n.choose (j+1):ℝ)*(j+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
  by_cases hj : j ≤ n
  · have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj] using hh
  simp [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.choose_eq_zero_of_lt (by omega : n < j+1)]

theorem summand_down (n j : ℕ) :
    (n+1:ℝ)^2 * summand n j = ((n:ℝ)+1-j)^2 * summand (n+1) j := by
  have he := congrArg (· ^ 2) (choose_down n j)
  unfold summand
  linear_combination (j.centralBinom:ℝ)*he

theorem summand_across (n j : ℕ) :
    (j+1:ℝ)^3 * summand n (j+1) = 2*(2*j+1)*((n:ℝ)-j)^2 * summand n j := by
  have he := congrArg (· ^ 2) (choose_across n j)
  have hh : (j+1:ℝ)*((j+1).centralBinom:ℝ) = 2*(2*j+1)*(j.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold summand
  linear_combination (j+1:ℝ)*((j+1).centralBinom:ℝ)*he +
    (n.choose j:ℝ)^2*((n:ℝ)-j)^2 * hh

set_option maxHeartbeats 800000 in
theorem walk_delta (n j : ℕ) :
    (n+2:ℝ)^2 * ((n+2:ℝ)^2 * summand (n+2) j -
      (10*(n+1:ℝ)*(n+2)+3)*summand (n+1) j + 9*(n+1:ℝ)^2*summand n j) =
      boundary (n+2) (j+1) - boundary (n+2) j := by
  have hv := summand_down (n+1) j
  have hh := summand_across (n+2) j
  unfold boundary
  push_cast at hv hh ⊢
  linear_combination 9*(n+2:ℝ)^2 * summand_down n j +
    (9*((n:ℝ)+1-j)^2-(10*(n+1:ℝ)*(n+2)+3))*hv -
    (3*(j+1:ℝ)-4*(n+2))*hh

theorem summand_eq (n m : ℕ) (hn : n < m) :
    ∑ j ∈ Finset.range m, summand n j = moment n := by
  rw [moment,tally_eq,Nat.cast_sum,← Nat.choose_eq_fast_choose]
  symm
  apply Eq.trans _ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hn))
    (f := summand n) ?_)
  · simp [summand,Nat.centralBinom]
  intro j _ hj
  simp only [Finset.mem_range] at hj
  simp [summand,Nat.choose_eq_zero_of_lt (by omega : n < j)]

theorem recurrence (n : ℕ) :
    (n+2:ℝ)^2 * moment (n+2) - (10*(n+1:ℝ)*(n+2)+3)*moment (n+1) +
      9*(n+1:ℝ)^2 * moment n = 0 := by
  have he := Finset.sum_congr (s₁ := Finset.range (n+3)) rfl (fun j _ => walk_delta n j)
  rw [Finset.sum_range_sub] at he
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    summand_eq _ (n+3) (by omega : n < n+3),
    summand_eq _ (n+3) (by omega : n+1 < n+3),
    summand_eq _ (n+3) (by omega : n+2 < n+3)] at he
  apply (mul_eq_zero.mp (he.trans (by simp [boundary,summand,Nat.choose_succ_self]))).resolve_left
  positivity

end Defect
end Kitaev
