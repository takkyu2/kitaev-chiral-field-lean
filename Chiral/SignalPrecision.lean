module

public import Chiral.SignalPhase

/-!
# Error propagation for a measured difference of fourth gaps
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

theorem signed_proximity {x v : ℝ} (hx : 0 < |x|) (he : e ≤ 1/2)
    (hv : |x-v| ≤ e*|x|) :
    0 < x*v ∧ |x|/2 ≤ |v| ∧ |v| ≤ 2*|x| ∧ abs (|x| - |v|) ≤ e*|x| := by
  have hb := (abs_abs_sub_abs_le_abs_sub _ _).trans hv
  have hw := mul_le_mul_of_nonneg_right he hx.le
  refine ⟨?_,by linarith only [hw,(abs_le.mp hb).2],
    by linarith only [hw,hx,(abs_le.mp hb).1],hb⟩
  rcases le_total 0 x with hx'|hx'
  · rw [abs_of_nonneg hx'] at hx hw hv
    exact mul_pos hx (by linarith only [hx,hw,(abs_le.mp hv).2])
  rw [abs_of_nonpos hx'] at hx hw hv
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith only [hx,hw,(abs_le.mp hv).1])

theorem relative_measured {x M y f : ℝ} (hx : 0 < |x|) (hm : 0 < M)
    (hM : M ≤ 2*|x|) (hd : abs (|x| - M) ≤ e*|x|)
    (hy : |y/M-1| ≤ f) : |y/|x|-1| ≤ e+2*f := by
  have hf := (abs_nonneg _).trans hy
  have he := (abs_energy_error hm hy).trans (mul_le_mul_of_nonneg_left hM hf)
  rw [div_sub_one hx.ne',abs_div,abs_abs,div_le_iff₀ hx,abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp he]

theorem Calibration.signal_test {s : ℝ} (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hc : 0 < c)
    (hs : c*Q.energy*Q.q^r ≤ |s|) (he : e ≤ 1/2)
    (hd : |s - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤ e*|s|) :
    0 < s*signedMass g Q ∧ c/24*Q.q^r ≤ |signedMass g Q| ∧
    mixedMass g Q ≤ 2*|s| ∧ abs (|s| - mixedMass g Q) ≤ e*|s| := by
  have hp : 0 < |s| := lt_of_lt_of_le (by positivity) hs
  obtain ⟨ho,h₁,h₂,h₃⟩ := signed_proximity hp he hd
  rw [signed_energy h hk hw] at h₁ h₂ h₃
  have hf : 0 < nodeFactor Q.axes := lt_of_lt_of_le zero_lt_one (factor_bounds h hw).1
  rw [← mul_assoc,mul_comm s,mul_assoc] at ho
  refine ⟨(mul_pos_iff_of_pos_left (by positivity : 0 < 4*Q.energy*nodeFactor Q.axes)).mp ho,
    ?_,h₂,h₃⟩
  apply le_of_mul_le_mul_left _ hk
  linarith only [hs,h₁,(h.mass_units hk hw).2]

end Claim
end Kitaev
