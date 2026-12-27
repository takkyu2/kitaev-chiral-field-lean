module

public import Chiral.BoundaryRatios
public import Chiral.BoundaryMagnetic

/-!
# A fixed anisotropic sample inside the common weak-field region
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

variable {ε : ℝ → ℝ} {s j : ℝ}

/-- All three exchanges are positive and pairwise distinct. -/
def axes (ρ : ℝ) : Triple := ![1,1-ρ/3,1-ρ/2]

theorem distinct_axes (hr : 0 < ρ) (hr' : ρ ≤ 1/80) :
    Window ρ (axes ρ) ∧ energyUnit (axes ρ) = 1 ∧
      0 < axes ρ 2 ∧ axes ρ 2 < axes ρ 1 ∧ axes ρ 1 < axes ρ 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> rw [abs_lt] <;> constructor <;> norm_num [axes] <;> linarith
  · change max (max (1:ℝ) (1-ρ/3)) (1-ρ/2) = 1
    rw [max_eq_left (by linarith : 1-ρ/3 ≤ 1),max_eq_left (by linarith)]
  change 0 < 1-ρ/2 ∧ 1-ρ/2 < 1-ρ/3 ∧ 1-ρ/3 < 1
  constructor
  · linarith
  constructor <;> linarith

/-- Explicitly admissible for both signs, with all axes unequal and fixed
before taking t small. The same tolerance is used in both asymptotic results. -/
theorem asymmetric (h : Branches ρ g ε) (hc : Calibration ρ g) :
    let X := axes ρ
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j s : ℝ, |j| = 1 → |s| = 1 →
      let Q := branch g ε X t j s
      let B := threshold ε (16*t)
      Q.K = X ∧ 0 < Q.K 2 ∧ Q.K 2 < Q.K 1 ∧ Q.K 1 < Q.K 0 ∧
      Q.h = ![t,-2*t,3*t] ∧ |Q.J| = 7*t ∧ 0 < Q.κ ∧ signedMass g Q = s*B ∧
        Phase Q (4*nodeFactor X*B) (ε (16*t)) s := by
  obtain ⟨hw,hx,ht,h₁,h₂⟩ := distinct_axes hc.1 hc.2.1
  filter_upwards [self_mem_nhdsWithin,h _ hw hx] with t ht' hu
  intro j s hj hs
  obtain ⟨hκ,_,_,hm,hp,_⟩ := hu j s hj hs
  exact ⟨rfl,ht,h₁,h₂,rfl,example_exchange _ _ ht' hj,hκ,hm,hp⟩

end Claim.Boundary
end Kitaev
