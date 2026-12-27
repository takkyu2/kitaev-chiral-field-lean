module

public import Chiral.FieldPatch
public import Chiral.SpokeFit

/-!
# Bounds from the common and transverse columns, including the plane limit
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Plane
open Filter Topology Wick Majorana Paths
open scoped MatrixOrder

theorem spoke_value (p : Point) : 61178/100 ≤ value p ∧ value p ≤ 61226/100 := by
  exact Spokes.sharp p.large (rail_legs p.period) p.silent
    (Bath.physical_channels p.hs p.even p.flat p.period p.vac p.silent 2).1
    (system p) (state p) (vacuum p).2 (vacuum p).1
    (fun a => (physical_inverse p.huge p.even p.flat p.period p.silent a).1)

theorem spoke_isotropic : 61178/100 ≤ isotropic ∧ isotropic ≤ 61226/100 :=
  ⟨ge_of_tendsto isotropic_result.2.2 (Eventually.of_forall fun p => (spoke_value p).1),
    le_of_tendsto isotropic_result.2.2 (Eventually.of_forall fun p => (spoke_value p).2)⟩

theorem spoke_mass : 61178/100 ≤ PlaneSpin.fieldMass 1 1 ∧ PlaneSpin.fieldMass 1 1 ≤ 61226/100 := by
  rw [PlaneSpin.fieldMass_iso]
  exact spoke_isotropic

end Defect.Plane

namespace WeakSpin
open PlaneSpin Bloch

theorem spoke_unit : 61178/100 ≤ cubic 1 ∧ cubic 1 ≤ 61226/100 := by
  simpa [cubic,ratio] using Defect.Plane.spoke_mass

theorem Around.spoke {K : Triple} (h : Around K) :
    61078/100 ≤ cubic K*K 2^2 ∧ cubic K*K 2^2 ≤ 61326/100 := by
  have hh := fieldMass_lip (h.cube.near 0) (h.cube.near 1) near_one near_one
  have hs := (le_div_iff₀ massLip_pos).mp (le_min_iff.mp h.test).2
  obtain ⟨hu,hv⟩ := Defect.Plane.spoke_mass
  rw [h.cube.cubic_eq]
  constructor <;> linarith only [hu,hv,hs,(abs_le.mp hh).1,(abs_le.mp hh).2]

end WeakSpin
end Kitaev
