module

public import Chiral.PlaneShift

/-!
# Removal of the auxiliary spectral shift on the physical edge
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def H (a : Axis) : Field := T + (2:ℂ) • E a
def bumped (a : Axis) : Field := H a + (4:ℝ) • (1:Field)
def back (a : Axis) (p : Point) := (bumped a p)⁻¹
def rayOp (a : Axis) (p : Point) := (H a p)⁻¹

theorem H_lower (a : Axis) (p : Point) : (21904/100000:ℝ) • (1:Spin p) ≤ H a p :=
  price_lower ((by decide +kernel : 29 ≤ (10:ℕ)^430).trans p.large)
    p.even p.flat p.period p.i a

theorem bump_lower (a : Axis) (p : Point) :
    (21904/100000 + 4:ℝ) • (1:Spin p) ≤ bumped a p := by
  rw [add_smul]
  exact add_le_add (H_lower a p) le_rfl

theorem bumped_bound (a : Axis) (p : Point) : ‖back a p‖ ≤ (21904/100000 + 4:ℝ)⁻¹ :=
  (inverse_control (by norm_num) (bump_lower a p)).2

theorem ray_bound (a : Axis) (p : Point) : ‖rayOp a p‖ ≤ (21904/100000:ℝ)⁻¹ :=
  (inverse_control (by norm_num) (H_lower a p)).2

theorem bumped_left (a : Axis) : back a * bumped a = 1 := by
  funext p
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control (by norm_num) (bump_lower a p)).1.isUnit)

theorem bumped_right (a : Axis) : bumped a * back a = 1 := by
  funext p
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control (by norm_num) (bump_lower a p)).1.isUnit)

theorem ray_right (a : Axis) : H a * rayOp a = 1 := by
  funext p
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control (by norm_num) (H_lower a p)).1.isUnit)

theorem ray_left (a : Axis) : rayOp a * H a = 1 := by
  funext p
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control (by norm_num) (H_lower a p)).1.isUnit)

theorem edge_unit (a : Axis) (p : Point) : ‖E a p‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Reflection.unit ⟨(system p).links a,(cliff p).1 a⟩)

theorem stable_back (a : Axis) : Stable (back a) := by
  let J := (-2:ℂ) • E a
  have he : freeInv 4 * (bumped a + J) = 1 := by
    rw [show bumped a + J = freePlus 4 by unfold J bumped H freePlus; rw [neg_smul]; abel]
    exact free_left (by norm_num)
  have hh (p : Point) : ‖(freeInv 4 * J) p‖ ≤ 1/2 := by
    have hu : ‖J p‖ ≤ 2 := by simp [J,norm_smul,edge_unit]
    exact (Col.mul_small (free_bound (by norm_num : (0:ℝ) < 4) p) hu).trans (by norm_num)
  intro X hx
  exact solve_fit linear_word ((uniform_bound (bumped_bound a)).mul hx.uniform)
    (stable_free _ hx) (stable_free.mul ((stable_E a).scale (-2))) hh
    (by norm_num) (resolvent_identity he (bumped_right a) X)

theorem stable_ray (a : Axis) : Stable (rayOp a) := by
  intro X hx
  have hb : Stable ((4:ℝ) • back a) := by
    rw [← real_smul]
    exact (stable_back a).scale _
  exact solve_fit linear_word ((uniform_bound (ray_bound a)).mul hx.uniform)
    (stable_back a _ hx) hb (shifted_bound (by norm_num : (0:ℝ) ≤ 4) (bumped_bound a))
    (by norm_num) (scalar_identity (bumped_left a) (ray_right a) X)

end Plane

end Defect
end Kitaev
