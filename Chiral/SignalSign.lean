module

public import Chiral.SignalContrast

/-!
# Recover the orientation and compare the measured absolute gap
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

theorem energy_compare {M x y v f : ℝ} (hp : 0 < M) (hm : |v| = M) (he : e ≤ 1/2)
    (hx : |x-v| ≤ e*M) (hy : |y/M-1| ≤ f) :
    0 < x*v ∧ |y/|x| - 1| ≤ 2*(e+f) := by
  have hb := hx.trans (mul_le_mul_of_nonneg_right he hp.le)
  have hd := (abs_abs_sub_abs_le_abs_sub x v).trans hx
  rw [hm] at hd
  have hx' : M/2 ≤ |x| := by
    linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right he hp.le]
  have hn : 0 < |x| := lt_of_lt_of_le (half_pos hp) hx'
  constructor
  · rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv] at hm
      exact mul_pos (by linarith only [hp,hm,(abs_le.mp hb).1]) (by linarith)
    rw [abs_of_nonpos hv] at hm
    exact mul_pos_of_neg_of_neg (by linarith only [hp,hm,(abs_le.mp hb).2]) (by linarith)
  have ey := abs_energy_error hp hy
  have hz : 0 ≤ e+f := add_nonneg
    ((nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) hp)) ((abs_nonneg _).trans hy)
  rw [div_sub_one hn.ne',abs_div,abs_abs,div_le_iff₀ hn,abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp ey,
    mul_le_mul_of_nonneg_left hx' hz]

theorem signed_energy (h : Calibration ρ g) (hk : 0 < Q.energy) (hw : Window ρ Q.axes) :
    |4*Q.energy*nodeFactor Q.axes*signedMass g Q| = mixedMass g Q := by
  have hf : 0 < nodeFactor Q.axes := lt_of_lt_of_le zero_lt_one (factor_bounds h hw).1
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4*Q.energy*nodeFactor Q.axes),mixedMass]
  ring

theorem FiniteBand.compare {f : ℝ} (h : FiniteBand Q (mixedMass g Q) f) (hg : Calibration ρ g)
    (hk : 0 < Q.energy) (hw : Window ρ Q.axes) (he : e ≤ 1/2)
    (hx : ∀ᶠ n in atTop,
      |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤ e*mixedMass g Q) :
    ∀ᶠ n in atTop, 0 < contrast Q n * signedMass g Q ∧
      |fourthGap Q n / |contrast Q n| - 1| ≤ 2*(e+f) := by
  have hf : 0 < nodeFactor Q.axes := lt_of_lt_of_le zero_lt_one (factor_bounds hg hw).1
  filter_upwards [hx,h.estimate] with n hn he'
  obtain ⟨ha,hb⟩ := energy_compare h.1 (signed_energy hg hk hw) he hn he'
  rw [← mul_assoc,mul_comm (contrast Q n),mul_assoc] at ha
  exact ⟨(mul_pos_iff_of_pos_left (by positivity : 0 < 4*Q.energy*nodeFactor Q.axes)).mp ha,hb⟩

end Claim
end Kitaev
