module

public import Chiral.BlurError
public import Chiral.StarBalance
public import Chiral.TunedSilence

/-!
# Cancellation of all the second and third order counterterms before averaging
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

def term₂ (x y J : ℝ) (h : Triple) := counter x y (evenTwo x y J h)
def term₃ (x y J : ℝ) (h : Triple) :=
  counter x y (evenThree x y J h) + (Coupled.product h:ℂ) • massTerm x y

def deduction (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) (p : Cell L) :=
  s p^2 • layout (term₂ x y J h) L p + s p^3 • layout (term₃ x y J h) L p

def adjusted (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) (p : Cell L) :=
  rawTwo x y J h s p + (rawThree x y J h s p - Coupled.product h • balance x y s p) -
    deduction x y J h s p

def fixedAt (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) :=
  amplitude s 2 (layout (residual₂ x y J h) L) + amplitude s 3 (layout (residual₃ x y J h) L)

def adjustedError := freeze₂+(freeze₃+balanceError)

theorem adjust_balance (hx : Near x) (hy : Near y) (hu : Weak J h 1) (hs : Thermal.Slow s)
    (hl : Even L) (hL : 16 < L) (p : Cell L) :
    FlatError (rawThree x y J h s p - Coupled.product h • balance x y s p)
      (s p^3 • (layout (evenThree x y J h) L p +
        Coupled.product h • layout (join (fieldStar x y)) L p)) (freeze₃+balanceError) := by
  apply ((frozen_three hx hy hu hs hl hL p).shift _).step
  have he := (balance_error hx hy hs p).scaled
    (show |Coupled.product h| ≤ 1 by simpa using hu.product)
  have ha := FlatError.of_eq (X := s p^3 • layout (evenThree x y J h) L p)
    (Y := s p^3 • layout (evenThree x y J h) L p) rfl
  have hb := ha.plus he
  rw [zero_add,smul_sub,smul_comm (Coupled.product h),smul_comm (Coupled.product h),
    ← add_sub_assoc,← smul_add,← smul_add] at hb
  exact hb

theorem adjust_error (hx : Near x) (hy : Near y) (hu : Weak J h 1) (hs : Thermal.Slow s)
    (hl : Even L) (hL : 16 < L) (p : Cell L) :
    FlatError (adjusted x y J h s p) (fixedAt x y J h s p) adjustedError := by
  have he := ((frozen_two hx hy hu hs hl hL p).plus (adjust_balance hx hy hu hs hl hL p)).shift
    (deduction x y J h s p)
  unfold adjusted
  apply he.change rfl
  congr 2
  simp only [deduction,layout,term₂,term₃,fixedAt,Pi.add_apply,amplitude,residual₂,
    residual₃,removeEven,removeOdd,Pi.sub_apply,Pi.smul_apply,Complex.coe_smul,smul_add,smul_sub]
  abel

end PlaneSpin
end Kitaev
