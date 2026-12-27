module

public import Chiral.FarStar
public import Chiral.PolarBlock

/-!
# The local filtered interaction has the certified periodic compression
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Patch
namespace Orbit

theorem projects_star (hw : 0 < w) (hu : w ≤ barrier) : projects (starField 1 1 w) := by
  apply Eventually.of_forall
  intro o
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  have he := sub_le_iff_le_add'.mp
    (abs_le.mp (torus_flat o.large near_one near_one (hm.trans (maxMass_le _)) o.guard.flat)).2
  exact responseStar_block o.large o.guard.even near_one near_one he o.hq.1
    ((o.hq.2.2 o.Q).mp o.hq.1.isIdempotentElem.eq).2 hw hu (home o.L)

theorem calibrated_star {M : Table} (hw : 0 < w) (hu : w ≤ barrier)
    (hs : Sound 1 1 (starField 1 1 w) M) (hl : Localized (starField 1 1 w) 6 d) :
    massPart 1 1 M = Defect.Plane.isotropic := by
  obtain ⟨_,V,_,hf,hv⟩ := protected_star hw
  exact calibrated hs hl (projects_star hw hu) hf (Eventually.of_forall hv)

end Orbit

end PlaneSpin
end Kitaev
