module

public import Chiral.SignalPhase
public import Chiral.MeasuredFamily

/-!
# A signed estimator of the response including exact leading cancellation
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

/-- Remove the known three-spin offset before dividing by the signed field product. -/
def extracted (Q : Input) (n : ℕ) :=
  (contrast Q n / (4*Q.energy*nodeFactor Q.axes) - Q.κ/Q.energy) / Coupled.product Q.field

theorem recovery_identity {n : ℕ} (hk : 0 < Q.energy) (hf : 0 < nodeFactor Q.axes)
    (hp : Coupled.product Q.field ≠ 0) (g : Triple → ℝ) :
    (extracted Q n - g Q.axes) * (4*Q.energy*nodeFactor Q.axes*Coupled.product Q.field) =
    contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q := by
  have hm : signedMass g Q = Q.κ/Q.energy + g Q.axes * Coupled.product Q.field := by
    simp only [signedMass,Input.field,Coupled.normalize,Coupled.product]
    ring
  rw [extracted,hm]
  field_simp
  ring

theorem Calibration.recovery {n : ℕ} (h : Calibration ρ g)
    (hk : 0 < Q.energy) (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hc : 0 < c) (hA : 0 < A)
    (hb : c*Q.q^r ≤ |Coupled.product Q.field|)
    (hd : |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤
      A*Q.energy*Q.q^(r+η)) :
    |extracted Q n - g Q.axes| ≤ (A/c)*Q.q^η := by
  have hf := (factor_bounds h hw).1
  have hf' : 0 < nodeFactor Q.axes := zero_lt_one.trans_le hf
  have hp : 0 < |Coupled.product Q.field| := lt_of_lt_of_le (by positivity) hb
  have hv : Q.energy*(c*Q.q^r) ≤ 4*Q.energy*nodeFactor Q.axes*|Coupled.product Q.field| :=
    mul_le_mul (by linarith only [hk,mul_le_mul_of_nonneg_left hf hk.le]) hb (by positivity)
      (by positivity)
  rw [← recovery_identity hk hf' (abs_pos.mp hp),abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 4*Q.energy*nodeFactor Q.axes)] at hd
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Q.energy*(c*Q.q^r))
  exact ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hd).trans_eq (by
    rw [Real.rpow_add hq]; field_simp)

end Claim
end Kitaev
