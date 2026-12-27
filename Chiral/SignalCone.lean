module

public import Chiral.SignalSign

/-!
# Detecting the mass condition from a subsequence of measured contrasts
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

theorem Calibration.mass_units (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) :
    Q.energy * |signedMass g Q| ≤ mixedMass g Q ∧
    mixedMass g Q ≤ 12*Q.energy * |signedMass g Q| := by
  have hs := factor_bounds h hw
  have hw' : 0 ≤ Q.energy * |signedMass g Q| := by positivity
  rw [mixedMass]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hs.1 hw',
    mul_le_mul_of_nonneg_right hs.2 hw',hw']

theorem Calibration.detect (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hc : 0 < c)
    (hx : ∀ᶠ n in atTop, |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤
      c/2*Q.energy*Q.q^r)
    (hh : c*Q.q^r ≤ |signedMass g Q| ∨
      (∃ᶠ n in atTop, c*Q.energy*Q.q^r ≤ |contrast Q n|)) :
    c/24 * Q.q^r ≤ |signedMass g Q| := by
  rcases hh with hz|hz
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hq.le r)) hz
  obtain ⟨n,hn,he⟩ := (hz.and_eventually hx).exists
  have ht := (abs_abs_sub_abs_le_abs_sub _ _).trans he
  rw [signed_energy h hk hw] at ht
  apply le_of_mul_le_mul_left _ hk
  linarith only [hn,h.mass_units hk hw |>.2,(abs_le.mp ht).2]

theorem contrast_relative (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hd : 0 < d) (ht : 0 < τ) (hA : 0 < A)
    (hz : d*Q.q^r ≤ |signedMass g Q|) :
    A*Q.energy * Q.q^(r*(1+τ)) ≤
      (A/d^(1+τ)) * |signedMass g Q|^τ * mixedMass g Q := by
  have hp : 0 < |signedMass g Q| := lt_of_lt_of_le (by positivity) hz
  have hs : 0 < d^(1+τ) := Real.rpow_pos_of_pos hd _
  calc
    _ = A/d^(1+τ)*Q.energy*(d*Q.q^r)^(1+τ) := by
      rw [Real.mul_rpow hd.le (Real.rpow_nonneg hq.le r),← Real.rpow_mul hq.le]
      field_simp
    _ ≤ A/d^(1+τ)*Q.energy* |signedMass g Q|^(1+τ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hz (by positivity))
        (by positivity)
    _ = A/d^(1+τ) * |signedMass g Q|^τ * (Q.energy * |signedMass g Q|) := by
      rw [Real.rpow_add hp,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.mass_units hk hw).1 (by positivity)

end Claim
end Kitaev
