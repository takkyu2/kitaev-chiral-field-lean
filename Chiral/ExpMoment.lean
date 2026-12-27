module

public import Chiral.Moment

/-!
# Exponential square-root comparison against a gapped reference
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace LocalMoment
open Polynomial Filter Real Set MeasureTheory
open scoped Topology


def powerFilter (n : ℕ) : ℝ[X] := (1-X)^(2*n)

theorem filter_degree (n : ℕ) : (powerFilter n).natDegree < 2*n+1 := by
  rw [powerFilter,natDegree_pow]
  have h := natDegree_sub_le (1 : ℝ[X]) X
  rw [natDegree_one,natDegree_X] at h
  exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul_left (2*n) h)

theorem filter_eval (n : ℕ) (x : ℝ) : eval x (powerFilter n) = (1-x)^(2*n) := by
  simp [powerFilter]

theorem filter_nn (n : ℕ) (x : ℝ) : 0 ≤ eval x (powerFilter n) := by
  rw [filter_eval,mul_comm 2 n,pow_mul]
  exact sq_nonneg _

theorem filter_growth {n : ℕ} (hn : 0 < n) (s : ℝ) :
    1+((1:ℝ)*s)^2 ≤ eval (-(s^2)) (powerFilter n) := by
  rw [filter_eval,sub_neg_eq_add,one_mul]
  exact le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by omega)

theorem filter_decay {x a : ℝ} (ha : a ≤ x) (hx : x ≤ 1) (n : ℕ) :
    eval x (powerFilter n) ≤ exp (-(a*(2*n))) := by
  have h : 1-x ≤ exp (-a) := by linarith only [add_one_le_exp (-a),ha]
  rw [filter_eval]
  refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hx) h (2*n)) ?_
  rw [← exp_nat_mul]
  push_cast
  exact le_of_eq (congrArg exp (by ring))

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x a : ι → ℝ} {y b : κ → ℝ} {d : ℝ} {n : ℕ}

theorem matches_exp (hn : 0 < n) (hm : Matches x a y b (2*n+1))
    (hx : ∀ i, 0 ≤ x i) (hd : 0 ≤ d) (hy : ∀ i, d ≤ y i) (hy' : ∀ i, y i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hb' : ∑ i, b i = 1) :
    |absSum x a - absSum y b| ≤ exp (-(d*(2*n))) := by
  have he := matches_bound (filter_degree n) (fun i _ => filter_nn n i)
    (filter_growth hn) zero_lt_one hm hx (fun i => hd.trans (hy i)) ha hb
  rw [div_one] at he
  refine le_trans he ?_
  calc
    _ ≤ ∑ j, b j * exp (-(d*(2*n))) := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (filter_decay (hy j) (hy' j) n) (hb j)
    _ = _ := by rw [← Finset.sum_mul,hb',one_mul]

end LocalMoment
end Kitaev
