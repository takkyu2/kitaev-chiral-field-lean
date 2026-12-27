module

public import Chiral.SignalError

/-!
# A signed estimate even when the unprobed leading mass vanishes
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

theorem half_difference {x y a b : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) :
    |(x-y)/2 - (a-b)/2| ≤ e := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy]

/-- Neither a gap nor a mass lower bound at the central coupling is used. -/
theorem Mixed.contrast_estimate (h : Mixed ρ g) (hg : Calibration ρ g)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → 0 < Q.q → Q.q < δ →
    ∀ᶠ n in atTop, |contrast Q n - 4*Q.energy*nodeFactor Q.axes*signedMass g Q| ≤
      A*Q.energy*Q.q^(4-η) := by
  let u := (1-η)/3
  have hu : 0 < u := by unfold u; linarith
  have he : 3*u + 3 = 4 - η := by unfold u; ring
  obtain ⟨B,δ,hB,hδ,hf⟩ := h (1/32) 3 u (by norm_num) le_rfl hu (by unfold u; linarith)
  refine ⟨624*B*52^u,δ/4,by positivity,by positivity,?_⟩
  intro Q hk hw hq hq'
  have hb (b : ℝ) (ha : |b| = 27) :
      ∀ᶠ n in atTop, |fourthGap (bias Q b) n - mixedMass g (bias Q b)| ≤
        (624*B*52^u)*Q.energy*Q.q^(4-η) := by
    have hl : 1/32 * (4*Q.q)^(3:ℝ) ≤ |signedMass g (bias Q b)| := by
      refine le_trans ?_ (hg.bias_range hk hw hq ha).1
      rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact le_of_eq (by ring)
    have hp := hf (4*Q.q) (by positivity) (by linarith) (bias Q b) hk hw (bias_q hk hq ha) hl
    exact FiniteBand.probe hg hk hw hq ha hB hu he hp.1
  filter_upwards [hb 27 (by norm_num),hb (-27) (by norm_num)] with n hp hn
  rw [← hg.centered hk hw,contrast]
  exact half_difference hp hn

end Claim
end Kitaev
