module

public import Chiral.SignalInput

/-!
# From the relative fourth-gap error at a probe to a signed energy bound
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

theorem factor_bounds (h : Calibration ρ g) (hw : Window ρ X) :
    1 ≤ nodeFactor X ∧ nodeFactor X ≤ 3 := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := h.2.2.2.2.2.1 X hw
  exact ⟨h₁,h₂⟩

theorem abs_energy_error {M E : ℝ} (hm : 0 < M) (he : |E/M-1| ≤ e) :
    |E-M| ≤ e*M := by
  have h := mul_le_mul_of_nonneg_right he hm.le
  have hv : |E/M-1| * M = |E-M| := by
    calc
      _ = |E/M-1| * |M| := by rw [abs_of_pos hm]
      _ = _ := by rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hm.ne',one_mul]
  rwa [hv] at h

theorem FiniteBand.probe {B : ℝ} (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hb : |b| = 27)
    (hB : 0 < B) (hu : 0 < u) (he : 3*u+3 = 4-η)
    (hf : FiniteBand (bias Q b) (mixedMass g (bias Q b))
      (B * |signedMass g (bias Q b)|^u)) :
    ∀ᶠ n in atTop, |fourthGap (bias Q b) n - mixedMass g (bias Q b)| ≤
      (624*B*52^u)*Q.energy*Q.q^(4-η) := by
  have hz := (h.bias_range hk hw hq hb).2
  have hm : mixedMass g (bias Q b) ≤ Q.energy*(4*(52*Q.q^3)*3) := by
    change Q.energy * (4 * |signedMass g (bias Q b)| * nodeFactor Q.axes) ≤ _
    have hs := (factor_bounds h hw).2
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num))
        (zero_le_one.trans (factor_bounds h hw).1) |>.trans
          (mul_le_mul_of_nonneg_left hs (by positivity))) hk.le
  have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hz hu.le) hB.le
  filter_upwards [hf.estimate] with n hn
  refine (abs_energy_error hf.1 hn).trans ((mul_le_mul ht hm hf.1.le (by positivity)).trans_eq ?_)
  rw [← he,Real.rpow_add hq,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 52) (by positivity),
    ← Real.rpow_natCast_mul hq.le,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast Q.q 3]
  ring

end Claim
end Kitaev
