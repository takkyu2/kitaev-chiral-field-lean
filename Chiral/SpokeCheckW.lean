module

public import Chiral.SpokeArithmetic
public import Chiral.SpokePrimary
public import Chiral.SpokeAdjoint

/-!
# Endpoint, support, divisibility and first primal certificate
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Defect.Bath Defect.Bath.Col
open scoped MatrixOrder

set_option maxHeartbeats 160000000
set_option maxRecDepth 100000

theorem inputs :
    bounds primaryW 5 8 = true ∧ bounds primaryZ 30 39 = true ∧
    bounds adjointZ 430 600 = true ∧ bounds adjointW 2100 3200 = true ∧
    divisible 1 primaryZ = true ∧ bounds (rotate 1 primaryZ) 24 24 = true ∧
    headCheck primaryZ = true := by decide +kernel

theorem residual_w :
    powerCheck (deltaW primaryW) 1613 (10^6) = true ∧
    valueCheck adjointW (deltaW primaryW) 25277 = true := by decide +kernel

end Defect.Spokes
end Kitaev
