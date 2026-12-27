module

public import Chiral.BoundaryAxes

/-!
# Saturating the exchange bound on a fixed magnetic ray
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

/-- The angular cutoff for this direction is 1/36. -/
def ray (ε : ℝ → ℝ) (X : Triple) (t j s : ℝ) : Input :=
  ⟨X,j*exchangeLimit ε (6*t),![t,2*s*t,3*t],0⟩

theorem ray_axes (hx : energyUnit X = 1) :
    (ray ε X t j s).axes = X := by
  funext i
  simp [Input.axes,Coupled.normalize,Input.energy,ray,hx]

theorem ray_amp (hx : energyUnit X = 1) (ht : 0 < t) (hs : |s| = 1) :
    (ray ε X t j s).amp = 6*t := by
  rw [Input.amp,show (ray ε X t j s).energy = 1 from hx,div_one]
  change |t| + |2*s*t| + |3*t| = _
  rw [abs_of_pos ht,abs_mul,abs_mul,hs,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity)]
  ring

theorem ray_exchange (ht : 0 < t) (hj : |j| = 1) :
    |(ray ε X t j s).J| = exchangeLimit ε (6*t) := by
  change |j*exchangeLimit ε (6*t)| = _
  rw [abs_mul,hj,abs_of_pos (exchange_pos ε (by positivity)),one_mul]

theorem ray_product (ε : ℝ → ℝ) (X : Triple) (t j s : ℝ) :
    Coupled.product (ray ε X t j s).h = 6*s*t^3 := by
  change t*(2*s*t)*(3*t) = _
  ring

theorem ray_field (hx : energyUnit X = 1) (ht : 0 < t) (hs : |s| = 1) :
    |Coupled.product (ray ε X t j s).field| = (1:ℝ)/36 * (6*t)^3 := by
  have hf : (ray ε X t j s).field = (ray ε X t j s).h := by
    funext i
    simp [Input.field,Coupled.normalize,Input.energy,ray,hx]
  rw [hf,ray_product,abs_mul,abs_mul,hs,abs_of_pos (pow_pos ht 3),
    abs_of_pos (by norm_num : (0:ℝ)<6)]
  ring

theorem ray_lead (hx : energyUnit X = 1) (ht : 0 < t) (hs : |s| = 1) :
    magneticMass g (ray ε X t j s) = 24*nodeFactor X*g X*t^3 := by
  rw [magneticMass,ray_axes hx,ray_product,abs_mul,abs_mul,hs,abs_of_pos (pow_pos ht 3),
    abs_of_pos (by norm_num : (0:ℝ)<6),show (ray ε X t j s).energy = 1 from hx]
  ring

end Claim.Boundary
end Kitaev
