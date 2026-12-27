module

public import Chiral.DiagonalChoice

/-!
# A threshold between fourth order and every smaller fixed exponent
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

/-- The exponent lost in exchange for a relative error tending to zero. -/
structure Control (ε : ℝ → ℝ) : Prop where
  range : ∀ q, 0 < ε q ∧ ε q ≤ 1
  mono : MonotoneOn ε (Set.Ioi 0)
  zero : Tendsto ε (𝓝[>] 0) (𝓝 0)
  slack : ∀ᶠ q in 𝓝[>] (0:ℝ), q ^ ε q ≤ ε q

def threshold (ε : ℝ → ℝ) (q : ℝ) : ℝ := q ^ ((4:ℝ) - ε q)

variable {ε : ℝ → ℝ} {p q r : ℝ}

theorem threshold_pos (ε : ℝ → ℝ) (hq : 0 < q) : 0 < threshold ε q :=
  Real.rpow_pos_of_pos hq _

theorem Control.ordered (h : Control ε) (hp : 0 < p) (hl : p ≤ q) (hq : q ≤ 1) :
    threshold ε p ≤ threshold ε q := by
  have hq' := hp.trans_le hl
  have he : ε p ≤ ε q := h.mono hp hq' hl
  exact (Real.rpow_le_rpow hp.le hl (by linarith only [(h.range p).2] : 0 ≤ 4-ε p)).trans
    (Real.rpow_le_rpow_of_exponent_ge hq' hq (by linarith))

theorem Control.quartic (h : Control ε) :
    Tendsto (fun q => q^4 / threshold ε q) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ h.zero
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact div_nonneg (pow_nonneg (le_of_lt hq) 4) (threshold_pos ε hq).le
  filter_upwards [self_mem_nhdsWithin,h.slack] with q hq hs
  change 0 < q at hq
  rw [threshold,← Real.rpow_natCast q 4,← Real.rpow_sub hq,
    show (↑(4:ℕ):ℝ) - (4-ε q) = ε q by norm_num]
  exact hs

theorem power_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun q : ℝ => q ^ d) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hd.ne'] using right_limit.rpow_const (Or.inr hd.le)

theorem Control.below (h : Control ε) (hr : r < 4) :
    Tendsto (fun q => threshold ε q / q^r) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < (4-r)/2 := by linarith
  apply squeeze_zero' _ _ (power_limit hd)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact div_nonneg (threshold_pos ε hq).le (Real.rpow_pos_of_pos hq _).le
  filter_upwards [self_mem_nhdsWithin,right_limit.eventually_lt_const zero_lt_one,
    h.zero.eventually_lt_const hd] with q hq hu he
  change 0 < q at hq
  rw [threshold,← Real.rpow_sub hq]
  exact Real.rpow_le_rpow_of_exponent_ge hq hu.le (by linarith)

end Claim.Boundary
end Kitaev
