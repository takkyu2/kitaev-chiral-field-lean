module

public import Chiral.BoundaryExchange

/-!
# The magnetic product clears the variable threshold for every fixed direction cutoff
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

variable {x q β : ℝ}

theorem exchange_bounds (ht : 0 < t) (hu : t ≤ 1)
    (hε : ε (exchangeScale t) ≤ 1/3)
    (hs : exchangeScale t ^ ε (exchangeScale t) ≤ ε (exchangeScale t)) :
    t ≤ exchangeLimit ε t ∧ 2*exchangeLimit ε t ≤ exchangeScale t := by
  constructor
  · rw [exchange_power ε ht]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht hu
      (by linarith : (3:ℝ)/4 * (1 + ε (exchangeScale t)) ≤ 1)
  have hx := scale_pos ht
  rw [exchangeLimit,Real.rpow_add hx,Real.rpow_one]
  linarith only [hx,mul_le_mul_of_nonneg_left (hs.trans hε) hx.le]

theorem threshold_at_scale (hx : 0 < x) (hx' : x ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hs : x^d ≤ d) :
    (2*x^((1:ℝ)+d))^((4:ℝ)-d) ≤ 16*x^4*d := by
  have h₁ : (2:ℝ)^((4:ℝ)-d) ≤ 16 := by
    have hh : (2:ℝ)^((4:ℝ)-d) ≤ (2:ℝ)^((4:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
    norm_num at hh
    exact hh
  have h₂ : (4:ℕ)+(d:ℝ) ≤ (1+d)*(4-d) := by
    norm_num
    nlinarith
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hx.le,
    mul_assoc]
  refine mul_le_mul h₁ ?_ (by positivity) (by norm_num)
  apply (Real.rpow_le_rpow_of_exponent_ge hx hx' h₂).trans
  rw [Real.rpow_add hx,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem Control.accepts (he : Control ε) (ht : 0 < t) (ht' : exchangeScale t ≤ 1)
    (hs : exchangeScale t ^ ε (exchangeScale t) ≤ ε (exchangeScale t))
    (hβ : 16*ε (exchangeScale t) ≤ β)
    (hq : 0 < q) (hx : q ≤ 2*exchangeLimit ε t) (hu : q ≤ exchangeScale t) :
    threshold ε q ≤ β*t^3 := by
  let x := exchangeScale t
  have hx' : 0 < x := scale_pos ht
  have hd := he.range x
  have hmono : ε q ≤ ε x := he.mono hq hx' hu
  apply (Real.rpow_le_rpow_of_exponent_ge hq (hu.trans ht')
    (by linarith : 4-ε x ≤ 4-ε q)).trans
  apply (Real.rpow_le_rpow hq.le hx (by linarith only [hd.2])).trans
  have hb := threshold_at_scale hx' ht' hd.1 hd.2 hs
  apply hb.trans
  rw [show x^4 = t^3 from scale_cube ht]
  linarith only [mul_le_mul_of_nonneg_right hβ (pow_pos ht 3).le]

end Claim.Boundary
end Kitaev
