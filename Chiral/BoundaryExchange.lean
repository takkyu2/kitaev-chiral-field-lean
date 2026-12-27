module

public import Chiral.Subquartic

/-!
# An exchange range between the three-quarter scale and all larger powers
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

variable {ε : ℝ → ℝ} {s j : ℝ}

def exchangeScale (t : ℝ) : ℝ := t ^ ((3:ℝ)/4)

def exchangeLimit (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  exchangeScale t ^ ((1:ℝ) + ε (exchangeScale t))

theorem scale_pos (ht : 0 < t) : 0 < exchangeScale t := Real.rpow_pos_of_pos ht _

theorem exchange_pos (ε : ℝ → ℝ) (ht : 0 < t) : 0 < exchangeLimit ε t :=
  Real.rpow_pos_of_pos (scale_pos ht) _

theorem scale_small : Tendsto exchangeScale (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨power_limit (by norm_num),?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact scale_pos ht

theorem scale_cube (ht : 0 < t) : (exchangeScale t)^4 = t^3 := by
  rw [exchangeScale,← Real.rpow_mul_natCast ht.le,← Real.rpow_natCast t 3]
  norm_num

theorem exchange_power (ε : ℝ → ℝ) (ht : 0 < t) :
    exchangeLimit ε t = t ^ ((3:ℝ)/4 * (1 + ε (exchangeScale t))) :=
  (Real.rpow_mul ht.le _ _).symm

theorem Control.exchange_error (he : Control ε) :
    Tendsto (fun t => ε (exchangeScale t)) (𝓝[>] 0) (𝓝 0) :=
  he.zero.comp scale_small

theorem Control.three_quarters (he : Control ε) :
    Tendsto (fun t : ℝ => exchangeLimit ε t / t ^ ((3:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ he.exchange_error
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (exchange_pos ε ht).le (scale_pos ht).le
  filter_upwards [self_mem_nhdsWithin,scale_small.eventually he.slack] with t ht hs
  change exchangeLimit ε t / exchangeScale t ≤ _
  rw [exchangeLimit,Real.rpow_add (scale_pos ht),Real.rpow_one,
    mul_div_cancel_left₀ _ (scale_pos ht).ne']
  exact hs

theorem Control.all_larger (he : Control ε) (hr : 3/4 < r) :
    Tendsto (fun t : ℝ => t^r / exchangeLimit ε t) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < (r-3/4)/2 := by linarith
  apply squeeze_zero' _ _ (power_limit hd)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (Real.rpow_pos_of_pos ht r).le (exchange_pos ε ht).le
  filter_upwards [self_mem_nhdsWithin,right_limit.eventually_lt_const zero_lt_one,
    he.exchange_error.eventually_lt_const hd] with t ht ht' hε
  change 0 < t at ht
  rw [exchange_power ε ht,← Real.rpow_sub ht]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht'.le (by linarith)

end Claim.Boundary
end Kitaev
