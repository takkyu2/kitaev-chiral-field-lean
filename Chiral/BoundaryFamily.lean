module

public import Chiral.BoundaryScaling

/-!
# A microscopic family with nonzero exchange and both signs of near cancellation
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

/-- A fixed off-diagonal field direction with either sign of Heisenberg
exchange. K is the energy unit. -/
def exampleInput (X : Triple) (t j κ : ℝ) : Input :=
  ⟨X,j*(7*t),![t,-2*t,3*t],κ⟩

theorem example_axes (hx : energyUnit X = 1) :
    (exampleInput X t j b).axes = X := by
  funext i
  simp [Input.axes,Coupled.normalize,Input.energy,exampleInput,hx]

theorem example_product (X : Triple) (t j κ : ℝ) :
    Coupled.product (exampleInput X t j κ).h = -6*t^3 := by
  change t*(-2*t)*(3*t) = _
  ring

theorem example_norm (X : Triple) (j κ : ℝ) (ht : 0 < t) :
    magSize (exampleInput X t j κ).h = 6*t := by
  change |t| + |-2*t| + |3*t| = _
  rw [abs_of_pos ht,abs_of_neg (by linarith : -2*t < 0),abs_of_pos (by positivity)]
  ring

theorem example_exchange (X : Triple) (κ : ℝ) (ht : 0 < t) (hj : |j| = 1) :
    |(exampleInput X t j κ).J| = 7*t := by
  change |j*(7*t)| = _
  rw [abs_mul,hj,abs_of_pos (by positivity),one_mul]

/-- Both signs of the residual mass with the same sign of the bare bias. -/
def branch (g : Triple → ℝ) (ε : ℝ → ℝ) (X : Triple) (t j s : ℝ) :=
  exampleInput X t j (6*g X*t^3+s*threshold ε (16*t))

theorem branch_mass (hx : energyUnit X = 1) :
    signedMass g (branch g ε X t j s) = s*threshold ε (16*t) := by
  rw [signedMass,branch,example_axes hx,example_product]
  change _ / energyUnit X + g X * _ / energyUnit X ^ 3 = _
  rw [hx]
  simp only [exampleInput]
  ring

theorem phase_window (hw : Window ρ X) (h : Calibration ρ g) : 1 ≤ g X := by
  have hx : 0 < X 2 ∧ X 2 < 2 := by
    constructor <;> linarith only [abs_lt.mp (hw 2),h.2.1]
  obtain ⟨hg,hg',_⟩ := h.2.2.2.2.2.1 X hw
  have h₂ := pow_le_pow_left₀ hx.1.le hx.2.le 2
  linarith only [hg',mul_le_mul_of_nonneg_left h₂ hg.le]

end Claim.Boundary
end Kitaev
