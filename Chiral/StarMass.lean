module

public import Chiral.StarLocal
public import Chiral.HermFilter
public import Chiral.StarMatch
public import Chiral.NodeEven

/-!
# The microscopic chiral coefficient from a local filtered interaction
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

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

open Coupled Patch

def cutEnergy := barrier / 4

theorem cutEnergy_pos : 0 < cutEnergy := by unfold cutEnergy; linarith [barrier_pos]

theorem cutEnergy_le : cutEnergy ≤ barrier := by unfold cutEnergy; linarith [barrier_pos]

def fieldStar (x y : ℝ) := starField x y cutEnergy
def starTable (x y : ℝ) := node x y (fieldStar x y)
def fieldMass (x y : ℝ) := massPart x y (starTable x y)

theorem star_actual (x y w : ℝ) : Actual (starField x y w) :=
  Eventually.of_forall fun _t => herm_star x y w _

theorem star_sound (hx : Near x) (hy : Near y) (hw : 0 < w) :
    Sound x y (starField x y w) (node x y (starField x y w)) :=
  ((signed_star hx hy hw).standard hx hy).sound hx hy (m := 0) (star_local hx hy hw 6)

theorem star_odd (hx : Near x) (hy : Near y) (l e f : Bool) :
    starTable x y e l f (!l) = 0 :=
  (star_sound hx hy cutEnergy_pos).odd_cross hx hy (star_actual x y _)
    (signed_star hx hy cutEnergy_pos) (star_local hx hy cutEnergy_pos 6) _ _ _

theorem fieldMass_iso : fieldMass 1 1 = Defect.Plane.isotropic :=
  Orbit.calibrated_star cutEnergy_pos cutEnergy_le (star_sound near_one near_one cutEnergy_pos)
    (star_local near_one near_one cutEnergy_pos 6)

theorem fieldMass_certified : 488 ≤ fieldMass 1 1 ∧ fieldMass 1 1 ≤ 928 := by
  rw [fieldMass_iso]
  exact ⟨Defect.Plane.isotropic_result.1,Defect.Plane.isotropic_result.2.1⟩

theorem fieldMass_bound (hx : Near x) (hy : Near y) :
    |fieldMass x y| ≤ 4160*starBill cutEnergy 6 :=
  massPart_bound hx hy fun l => (star_sound hx hy cutEnergy_pos).bound hx hy
    (star_local hx hy cutEnergy_pos 6) false l true l

end PlaneSpin
end Kitaev
