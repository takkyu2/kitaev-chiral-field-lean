module

public import Chiral.SignalModel

/-!
# A cubic upper bound uniform on all input directions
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

theorem Calibration.coeff_bound (h : Calibration ρ g) (hw : Window ρ X) : |g X| ≤ 630 := by
  obtain ⟨hu,_,hv,_⟩ := h.2.2.2.2.2.1 X hw
  have hs : 79/80 < X 2 := by linarith only [(abs_lt.mp (hw 2)).1,h.2.1]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 79/80) hs.le 2
  rw [abs_of_pos hu]
  linarith only [hv,mul_le_mul_of_nonneg_left ht hu.le]

theorem kappa_bound (hk : 0 < Q.energy) : |Q.κ / Q.energy| ≤ Q.q^3 := by
  rw [abs_div,abs_of_pos hk]
  have h₀ : 0 ≤ |Q.κ|/Q.energy := by positivity
  have h₁ : (|Q.κ|/Q.energy)^((1:ℝ)/3) ≤ Q.q := le_max_right _ _
  have h₂ := pow_le_pow_left₀ (Real.rpow_nonneg h₀ _) h₁ 3
  rw [← Real.rpow_natCast _ 3,← Real.rpow_mul h₀] at h₂
  norm_num at h₂
  exact h₂

theorem Calibration.cubic_bound (h : Calibration ρ g) (hk : 0 < Q.energy)
    (hw : Window ρ Q.axes) : |signedMass g Q| ≤ 25 * Q.q^3 := by
  have hp : 0 ≤ Q.amp := by unfold Input.amp magSize; positivity
  have ha : Q.amp ≤ Q.q :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg Q.J)) hk.le).trans
      (le_max_left _ _)
  have hb := (product_third hk).trans (pow_le_pow_left₀ hp ha 3)
  rw [signedMass,show g Q.axes * Coupled.product Q.h / Q.energy^3 =
    g Q.axes * Coupled.product Q.field by
      simp only [Coupled.product,Input.field,Coupled.normalize]
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [kappa_bound hk,hb,
    mul_le_mul_of_nonneg_right (h.coeff_bound hw) (abs_nonneg (Coupled.product Q.field)),
    abs_nonneg (Coupled.product Q.field)]

end Claim
end Kitaev
