module

public import Chiral.BoundaryLimits
public import Chiral.SignalPhase

/-!
# A common tolerance at variable exponents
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

open Boundary

/-- One function of the perturbation size works for the mixed mass, both
tuned signs, and field-only chirality with an enlarged exchange interval. -/
theorem Calibration.at_boundary (hc : Calibration ρ g) (hs : Spectroscopy ρ g) :
    ∃ ε : ℝ → ℝ, Control ε ∧ Applies ρ g ε ∧ Branches ρ g ε ∧ MagneticRange ρ g ε := by
  obtain ⟨ε,he,ha⟩ := choose_tolerance hs (fun _ hk hw => hc.cubic_bound hk hw) Phase.orient
  refine ⟨ε,he,ha,ha.branches he hc (fun _ hw => hc.coeff_bound hw) Phase.orient,?_⟩
  exact ha.magnetic he (fun _ hk hw hκ => (field_bound (hc.bounds hw) hk hκ).1)
    (fun hk hw hκ hp ht => hp.no_chirality hk (zero_lt_one.trans_le (hc.bounds hw).1) hκ ht)

end Claim
end Kitaev
