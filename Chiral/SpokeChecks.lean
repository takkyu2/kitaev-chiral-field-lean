module

public import Chiral.SpokeCheckW

/-!
# Second primal residual, both transposed residuals and metric pairing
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

theorem residual_z :
    powerCheck (deltaZ primaryW primaryZ) 102 (10^4) = true ∧
    valueCheck adjointZ (deltaZ primaryW primaryZ) 7329 = true := by decide +kernel

theorem residual_j :
    powerCheck (deltaJ primaryZ adjointZ) 154 1000 = true ∧
    valueCheck primaryZ (weightCol (rotate 1 primaryZ)) 635924500 = true := by decide +kernel

theorem residual_k :
    powerCheck (deltaK adjointZ adjointW) 19 10 = true := by decide +kernel

end Defect.Spokes
end Kitaev
