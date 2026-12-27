module

public import Chiral.SpokeReadout
public import Chiral.SpokeValid

/-!
# Approximate physical tips and their exact action on the integral columns
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

def oddPart (X : Op d) := X - star X
def axis0 (D : Ladder d) := D 0 + star (D 0)
def crest (D : Ladder d) := (6:ℝ)⁻¹ •
  (Bath.scalar (commonChain.α 0) • D 0 + Bath.scalar (commonChain.β 0) • D 1)
def rootLeg (D : Ladder d) := oddPart (crest D)
def sideLeg (D : Ladder d) := oddPart (Bath.scalar verticalChain.first • D 15)
def localTip (D : Ladder d) := rootLeg D + sideLeg D
def bond0 (D : Ladder d) := axis0 D * localTip D
def star0 (D : Ladder d) := (3:ℝ) • (axis0 D * rootLeg D)

omit [DecidableEq d] [Fintype d] in
theorem odd_add (X Y : Op d) : oddPart (X+Y) = oddPart X + oddPart Y := by
  rw [oddPart,oddPart,oddPart,star_add]
  abel

omit [DecidableEq d] [Fintype d] in
theorem odd_real (c : ℝ) (X : Op d) : oddPart (c • X) = c • oddPart X := by
  rw [oddPart,oddPart,star_smul,star_trivial c,smul_sub]

theorem odd_error {u : ℝ} (h : ‖X-Y‖ ≤ u) : ‖oddPart X - oddPart Y‖ ≤ u+u := by
  rw [oddPart,oddPart,sub_sub_sub_comm,← star_sub]
  exact (norm_sub_le _ _).trans (add_le_add h ((norm_star _).le.trans h))

theorem ket_plus (D : Ladder d) (x y : Col) : ket D (plus x y) = ket D x + ket D y := by
  rw [ket,ket,ket,realize_plus,smul_add]

theorem ket_times (D : Ladder d) (k : ℤ) (x : Col) :
    ket D (times k x) = (k:ℝ) • ket D x := by
  rw [ket,ket,realize_times,smul_comm]

theorem ket_push (h : Moving radialChain T R P D) (i : ℕ) (x : Col) :
    ket D (push i x) = D i * ket D x := by
  rw [ket,ket,create_at h,Matrix.mul_smul]

theorem ket_pull (h : Moving radialChain T R P D) (hi : i < 30)
    (hx : valid 0 x = true) :
    ket D (pull i x)*R = star (D i) * (ket D x * R) := by
  rw [ket,ket,Matrix.smul_mul,Matrix.smul_mul,destroy_at h hi hx,Matrix.mul_smul]

theorem ket_flip (h : Moving radialChain T R P D) (hx : valid 0 x = true) :
    ket D (flip x) * R = axis0 D * (ket D x * R) := by
  rw [flip,ket_plus,ket_push h,add_mul,ket_pull h (by decide) hx,mul_assoc,axis0,add_mul]

theorem ket_swing (h : Moving radialChain T R P D) (hi : i < 30)
    (hx : valid 0 x = true) :
    ket D (swing i x)*R = oddPart (D i) * (ket D x * R) := by
  rw [swing,ket_plus,ket_push h,ket_times,Int.cast_neg,Int.cast_one,neg_one_smul,
    ← sub_eq_add_neg,sub_mul,ket_pull h hi hx,mul_assoc,oddPart,sub_mul]

end Defect.Spokes
end Kitaev
