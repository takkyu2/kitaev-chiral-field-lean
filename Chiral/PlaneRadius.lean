module

public import Chiral.PlaneSample

/-!
# A fixed plane patch stays away from the auxiliary spin string
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}

omit [NeZero L] in
theorem cast_dist (x : ZMod L) (i : ℤ) : ringDist x (x+i) ≤ i.natAbs := by
  have h (m : ℕ) : (m:ZMod L).val ≤ m := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  unfold ringDist
  rcases le_total 0 i with h₁|h₁
  · apply min_le_of_right_le
    rw [add_sub_cancel_left]
    have hh := h i.natAbs
    rwa [← Int.cast_natCast,show (i.natAbs:ℤ) = i by omega] at hh
  apply min_le_of_left_le
  rw [show x-(x+(i:ZMod L)) = ((-i:ℤ):ZMod L) by simp]
  have hh := h i.natAbs
  rwa [← Int.cast_natCast,show (i.natAbs:ℤ) = -i by omega] at hh

theorem View.distance (t : View) (r : Tile) : rad t.center (t.point r) ≤ size r := by
  rw [t.point_eq]
  have hp : size (t.signed r) = size r := by unfold signed; split <;> simp [size]
  rw [← hp]
  exact max_le_max (cast_dist _ _) (cast_dist _ _)

theorem View.out (t : View) (i : Strip) (h : 2*size i.1+2 ≤ t.side) :
    t.pin i ≠ .inl (far t.center) := by
  have hh : size i.1 < rad t.center (far t.center) :=
    lt_of_lt_of_le (far_corner (by omega : 2 ≤ t.side) (by omega : size i.1 < t.side/2)
      (t.center,false)).1 (le_max_left _ _)
  intro he
  have ht : t.point i.1 = far t.center := by
    unfold View.pin Wick.point at he
    split at he
    · contradiction
    exact Sum.inl.inj he
  rw [← ht] at hh
  exact (t.distance i.1).not_gt hh

end PlaneSpin
end Kitaev
