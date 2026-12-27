module

public import Chiral.MeasuredFamily

/-!
# Explicit bounds in microscopic energy units near the isotropic point
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {ι : Type} {l : Filter ι} {Q : ι → Input} {X : Triple} {g : Triple → ℝ}
variable {ρ A C β c r τ : ℝ}


def isotropicSlope (g : Triple → ℝ) := 6 * Real.sqrt 3 * g 1

theorem Calibration.isotropic (h : Calibration ρ g) :
    63578/10 < isotropicSlope g ∧ isotropicSlope g < 63628/10 := by
  have h₁ : 63578/10 < 6 * Real.sqrt 3 * (61178/100) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : 6 * Real.sqrt 3 * (61226/100) < 63628/10 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : 0 ≤ 6 * Real.sqrt 3 := by positivity
  exact ⟨h₁.trans_le (mul_le_mul_of_nonneg_left h.2.2.1 hn),
    (mul_le_mul_of_nonneg_left h.2.2.2.1 hn).trans_lt h₂⟩

/-- The final interval holds on the actual large-torus gaps for all sufficiently
small fields, including trajectories tending to the isotropic point. -/
theorem Magnetic.isotropic (h : Magnetic ρ g) (hg : Calibration ρ g)
    (hC : 0 ≤ C) (hβ : 0 < β)
    (hx : Tendsto (fun i => (Q i).axes) l (𝓝 1))
    (hsmall : Tendsto (fun i => (Q i).amp) l (𝓝 0))
    (hb : ∀ᶠ i in l, 0 < (Q i).energy ∧ (Q i).κ = 0 ∧
      0 < (Q i).amp ∧ β*(Q i).amp^3 ≤ |Coupled.product (Q i).field| ∧
      |(Q i).J| ≤ C*(Q i).energy*(Q i).amp) :
    Tendsto (fun w : ι × ℕ => scaledGap (Q w.1) w.2) (l.curry atTop)
      (𝓝 (isotropicSlope g)) ∧
    ∀ᶠ i in l, ∀ᶠ n : ℕ in atTop, 63578/10 < scaledGap (Q i) n ∧ scaledGap (Q i) n < 63628/10 := by
  have hw : Window ρ 1 := fun i => by simpa using hg.1
  have ht := h.family hg hC hβ hw hx hsmall hb
  rw [hg.2.2.2.2.1] at ht
  exact ⟨ht,eventually_curry_iff.mp ((ht.eventually_const_lt hg.isotropic.1).and
    (ht.eventually_lt_const hg.isotropic.2))⟩

end Claim
end Kitaev
