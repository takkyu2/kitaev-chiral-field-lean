module

public import Chiral.SignalPrecision

/-!
# Measurement tolerance at a fixed even size
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

theorem resolution_exponent (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    0 < 4-(r+3*τ) ∧ 4-(r+3*τ) < 1 := by
  obtain ⟨h₁,_⟩ := signal_exponent hr ht he
  constructor <;> linarith only [h₁,hr,ht,mul_le_mul_of_nonneg_right hr ht.le]

theorem measured_precision {s x y : ℝ} {n : ℕ}
    (hk : 0 < Q.energy) (hq : 0 < Q.q) (hc : 0 < c) (hA : 0 < A)
    (hx : |x-fourthGap (bias Q 27) n| ≤ Q.energy*Q.q^(r+3*τ))
    (hy : |y-fourthGap (bias Q (-27)) n| ≤ Q.energy*Q.q^(r+3*τ))
    (ht : s = (x-y)/2) (hs : c*Q.energy*Q.q^r ≤ |s|)
    (hd : |contrast Q n - z| ≤ A*Q.energy*Q.q^(r+3*τ)) :
    |s-z| ≤ (A+1)/c*Q.q^(3*τ)*|s| := by
  have me : |s-contrast Q n| ≤ Q.energy*Q.q^(r+3*τ) := by rw [ht]; exact half_difference hx hy
  calc
    _ ≤ |s-contrast Q n| + |contrast Q n - z| := abs_sub_le _ _ _
    _ ≤ Q.energy*Q.q^(r+3*τ) + A*Q.energy*Q.q^(r+3*τ) := add_le_add me hd
    _ = (A+1)/c*Q.q^(3*τ)*(c*Q.energy*Q.q^r) := by rw [Real.rpow_add hq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem Calibration.cubic_power (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (ht : 0 < τ) :
    |signedMass g Q|^τ ≤ 25^τ * Q.q^(3*τ) := by
  apply (Real.rpow_le_rpow (abs_nonneg _) (h.cubic_bound hk hw) ht.le).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 25) (pow_nonneg hq.le _),
    ← Real.rpow_natCast_mul hq.le]
  norm_num

end Claim
end Kitaev
