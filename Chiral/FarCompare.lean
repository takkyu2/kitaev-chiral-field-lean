module

public import Chiral.FarDrift
public import Chiral.EchoFilter

/-!
# The local cost of severing the remote star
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

open Propagation
namespace Orbit

def isoV := velocity (exchange 1 1) 0 0 0

theorem isoV_nn : 0 ≤ isoV :=
  (spin_speed (L := 2) (exchange 1 1) 0 0 0).nonneg

theorem motion (o : Orbit) (a : Axis) :
    LinearCost (exactH o.L 1 1 0) (severed (away o.L)) (Coupled.ends (home o.L) a)
      (distantPrice isoV 6/(o.L:ℝ)^6) 6 := by
  let r := o.L / 4
  have hb := o.large
  have hr : r+1 < rad (away o.L).1 (home o.L).1 := by
    rw [rad_symm]
    have h := far_corner o.guard.size (show r+1 < o.L / 2 by unfold r; omega) (home o.L)
    exact lt_of_lt_of_le h.1 (le_max_left _ _)
  have he := ends_piece (home o.L) a
  intro t
  rw [severed,sub_add_cancel_left,show ∀ A B : Obs o.L, bracket (-A) B = -bracket A B by
    intros; rw [bracket,bracket,neg_mul,mul_neg]; abel,norm_neg]
  apply (far_comm (loose_piece _) hr _).trans
  have hv : Speed (exactH o.L 1 1 0) 1 isoV := spin_speed _ _ _ _
  have hu := dynamic_loss (static_all 1 1 o.L) hv he.loc
    (show 8*1 ≤ r+1 by unfold r; omega) 6 t
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6)).trans
  exact distant_cost isoV_nn (norm_nonneg _) he.size (by unfold r; omega) 6

end Orbit

end PlaneSpin
end Kitaev
