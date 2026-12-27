module

public import Chiral.Marked

/-!
# Positive binomial majorants for a short segment of a plane wave
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B G : Op n}
variable {u v w : n → ℂ} {Q : (n → ℂ) → Prop} {a b c t h r : ℝ}
variable {K J M N : ℕ}

def powers (N : ℕ) := (Finset.range (N+1)).erase 0

theorem extend_power {R : Type} [CommSemiring R] (z : R) (h : K ≤ N) :
    (1+z)^K = 1 + ∑ j ∈ powers N, z^j * K.choose j := by
  have he : (1+z)^K = ∑ j ∈ Finset.range (N+1), z^j * K.choose j := by
    rw [add_comm,add_pow]
    simp only [one_pow,mul_one]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j hj hk
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega : K < j),Nat.cast_zero,mul_zero]
  rw [he,powers,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos N)),
    pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem price_powers (t : ℝ) (N : ℕ) :
    ∑ j ∈ powers N, t^j * N.choose j = (1+t)^N - 1 := by
  rw [extend_power t (le_refl N),add_sub_cancel_left]

theorem little_power (ht : 0 ≤ t) (hN : (N:ℝ)*t ≤ 1/2) :
    (1+t)^N - 1 ≤ 2*((N:ℝ)*t) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    push_cast at *
    rw [pow_succ]
    have he := ih (by linarith)
    nlinarith only [he,mul_le_mul_of_nonneg_right he ht,mul_le_mul_of_nonneg_right hN ht,
      sq_nonneg t]

theorem choose_le (h : K ≤ N) (j : ℕ) : (K.choose j : ℝ) ≤ N.choose j := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ,Nat.cast_add]
      exact ih.trans (le_add_of_nonneg_left (by positivity))

end Soft
end Kitaev
