module

public import Chiral.GrowthOrder

/-!
# Trading a single power of length for any fixed number of moments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {N i j n m k : ℕ} {a b c x y : ℝ} {u v w : ℤ}

theorem Cost.slack (h : Cost N a u) (hs : u+1 ≤ v) (hm : 8*v ≤ m) :
    a^(m+8) ≤ (power N v)^m := by
  rw [← Base.times v m]
  apply (h.pow _).weaken
  have hh := mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg m)
  push_cast
  linarith

theorem Cost.div_pow (h : Cost N a u) (v : ℤ) (n : ℕ) :
    Cost N (a/(power N v)^n) (u-v*n) := by
  rw [← Base.times]
  exact h.div _

theorem Base.rate (h : Base N) (hn : u ≤ 0) (hv : -u ≤ n) :
    0 < power N u ∧ power N u ≤ 1 ∧ 1 ≤ (N:ℝ)^n*power N u := by
  refine ⟨h.positive _,h.tiny hn,?_⟩
  rw [← Nat.cast_pow, nat_power,← h.add]
  exact h.unit (by omega)

theorem Base.conquer (h : Base N) (hx : u+1 ≤ v) (ha : 0 ≤ a) (hc : a ≤ 10^40) :
    a*power N u ≤ power N v :=
  ((h.fixed ha hc).mul (h.exact _)).weaken (by omega)

theorem Cost.small (h : Cost N a u) (hu : u ≤ -1) {k : ℕ} (hk : 0 < k)
    (hs : (k:ℝ) ≤ N) : a ≤ 1/(k:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have he : Cost N (k:ℝ) 1 := ⟨h.base,by positivity,hs.trans h.base.self.le⟩
  exact (h.mul he).unit (by omega)

theorem Base.large_enough (h : Base N) (j : ℕ) (hj : j ≤ 10^40) : (j:ℝ) ≤ N :=
  (show (j:ℝ) ≤ 10^40 by exact_mod_cast hj).trans h.large

end Schedule
end Kitaev
