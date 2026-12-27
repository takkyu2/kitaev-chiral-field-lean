module

public import Chiral.SignalScale

/-!
# Moving both probe Hamiltonians uniformly away from cancellation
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

theorem bias_q (hk : 0 < Q.energy) (hq : 0 < Q.q) (hb : |b| = 27) :
    (bias Q b).q ≤ 4*Q.q := by
  have hm : |(bias Q b).κ| / Q.energy ≤ (4*Q.q)^3 := by
    rw [← abs_of_pos hk,← abs_div]
    change |(Q.κ + b*Q.energy*Q.q^3)/Q.energy| ≤ _
    rw [add_div,show b*Q.energy*Q.q^3/Q.energy = b*Q.q^3 by field_simp]
    apply (abs_add_le _ _).trans
    rw [abs_mul,hb,abs_of_pos (pow_pos hq _),mul_pow]
    linarith only [kappa_bound hk,pow_pos hq 3]
  refine max_le ?_ ?_
  · have he : (|Q.J|+magSize Q.h)/Q.energy ≤ Q.q := le_max_left _ _
    exact he.trans (by linarith)
  have ht : 0 ≤ |(bias Q b).κ|/Q.energy := by positivity
  apply (Real.rpow_le_rpow ht hm (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 4*Q.q)]
  norm_num

theorem bias_mass (g : Triple → ℝ) (hk : 0 < Q.energy) (b : ℝ) :
    signedMass g (bias Q b) = signedMass g Q + b*Q.q^3 := by
  change (Q.κ + b*Q.energy*Q.q^3)/Q.energy + g Q.axes*Coupled.product Q.h/Q.energy^3 = _
  rw [signedMass,add_div,show b*Q.energy*Q.q^3/Q.energy = b*Q.q^3 by field_simp]
  ring

theorem Calibration.bias_range (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) (hq : 0 < Q.q) (hb : |b| = 27) :
    |signedMass g (bias Q b)| ∈ Set.Icc (2*Q.q^3) (52*Q.q^3) := by
  have hs := h.cubic_bound hk hw
  have he : |b*Q.q^3| = 27*Q.q^3 := by rw [abs_mul,hb,abs_of_pos (pow_pos hq _)]
  rw [bias_mass _ hk]
  have hh := abs_sub_le (signedMass g Q+b*Q.q^3) 0 (signedMass g Q)
  rw [add_sub_cancel_left,he,sub_zero,zero_sub,abs_neg] at hh
  constructor <;> linarith only [hs,he,hh,abs_add_le (signedMass g Q) (b*Q.q^3)]

theorem Calibration.centered (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) :
    (mixedMass g (bias Q 27) - mixedMass g (bias Q (-27)))/2 =
      4*Q.energy*nodeFactor Q.axes*signedMass g Q := by
  have hs := abs_le.mp (h.cubic_bound hk hw)
  have h₁ : 0 ≤ signedMass g Q + 27*Q.q^3 := by linarith only [hs.1,hs.2]
  have h₂ : signedMass g Q + -27*Q.q^3 ≤ 0 := by linarith only [hs.1,hs.2]
  rw [mixedMass,mixedMass,bias_mass _ hk,bias_mass _ hk,abs_of_nonneg h₁,abs_of_nonpos h₂]
  change (Q.energy * (4 * _ * nodeFactor Q.axes) -
    Q.energy * (4 * _ * nodeFactor Q.axes))/2 = _
  ring

end Claim
end Kitaev
