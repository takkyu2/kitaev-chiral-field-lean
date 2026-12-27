module

public import Chiral.EvenBounds
public import Chiral.NodeOdd

/-!
# The two exchange shifts and a single odd mass correction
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

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

def corrX (x y : ℝ) (A : Family) := xPart x y (ab (node x y A))
def corrY (x y : ℝ) (A : Family) := yPart x y (ab (node x y A))

def counter (x y : ℝ) (A : Family) := tune x y (node x y A)
def removeEven (x y : ℝ) (A : Family) := A - counter x y A

def massTerm (x y : ℝ) : Family := (fieldMass x y:ℂ) • join threeSum
def removeOdd (x y : ℝ) : Family := join (fieldStar x y) - massTerm x y

def residual₂ (x y J : ℝ) (h : Triple) := removeEven x y (evenTwo x y J h)
def residual₃ (x y J : ℝ) (h : Triple) :=
  removeEven x y (evenThree x y J h) + (Coupled.product h:ℂ) • removeOdd x y

def fee₂ := 8320*evenCost₂ 6
def fee₃ := 8320*evenCost₃ 6
def massFee := 4160*starBill cutEnergy 6

theorem corr_both (hx : Near x) (hy : Near y) (ha : Sound x y A (node x y A))
    (hl : Localized A 6 d) :
    |corrX x y A| ≤ 8320*d ∧ |corrY x y A| ≤ 8320*d := by
  have hh : 2*‖ab (node x y A)‖ ≤ 8320*d := by
    unfold ab
    linarith only [ha.bound hx hy hl false false true true]
  have he := parts_le hx hy (ab (node x y A))
  exact ⟨he.1.trans hh,he.2.trans hh⟩

def Corrects (x y : ℝ) (A : Family) (d : ℝ) :=
  |corrX x y A| ≤ d ∧ |corrY x y A| ≤ d

theorem correct₂ (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Corrects x y (evenTwo x y J h) (fee₂*u^2) := by
  rw [fee₂,mul_assoc]
  exact corr_both hx hy (two_sound hx hy hu) (two_local hx hy hu 6)

theorem correct₃ (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Corrects x y (evenThree x y J h) (fee₃*u^3) := by
  rw [fee₃,mul_assoc]
  exact corr_both hx hy (three_sound hx hy hu) (three_local hx hy hu 6)

theorem Corrects.nn (hc : Corrects x y A d) : 0 ≤ d :=
  (abs_nonneg _).trans hc.1

theorem zeroWeak : Weak 0 0 1 := by simp [Weak]

theorem fee₂_nn : 0 ≤ fee₂ := by
  simpa using (correct₂ near_one near_one zeroWeak).nn

theorem fee₃_nn : 0 ≤ fee₃ := by
  simpa using (correct₃ near_one near_one zeroWeak).nn

theorem massFee_nn : 0 ≤ massFee :=
  (abs_nonneg _).trans (fieldMass_bound near_one near_one)

theorem exchange_piece (t : View) (a : Axis) :
    Piece (t.center,false) 1 (exchangeTerm a t) 1 := by
  rw [exchangeTerm,sourceSite,t.origin]
  exact (arm_piece (t.center,t.flip) a).neg.recenter (by simp)

theorem counter_piece (hc : Corrects x y A d) (t : View) :
    Piece (t.center,false) 1 (counter x y A t) (2*d) := by
  apply (((exchange_piece t 0).scale (corrX x y A)).add
    ((exchange_piece t 1).scale (corrY x y A))).mono
  rw [mul_one,mul_one,two_mul]
  exact add_le_add hc.1 hc.2

theorem joined_piece (t : View) :
    Piece (t.center,false) 1 (join threeSum t) 6 := by
  have he (v : View) : Piece (v.center,false) 1 (threeSum v) 3 := by
    simp only [threeSum,Finset.sum_apply,threeTerm,sourceSite,v.origin]
    apply (Piece.sum fun a => (triple_piece v.center v.flip a).neg).mono
    norm_num [Axis]
  exact ((he t).add (he t.rev)).mono (by norm_num)

theorem mass_piece (hx : Near x) (hy : Near y) (t : View) :
    Piece (t.center,false) 1 (massTerm x y t) (massFee*6) :=
  ((joined_piece t).scale (fieldMass x y)).mono
    (mul_le_mul_of_nonneg_right (fieldMass_bound hx hy) (by norm_num))

end PlaneSpin
end Kitaev
