module

public import Chiral.SettingCost
public import Chiral.SettingSymmetry
public import Chiral.RapidCells

/-!
# Cellwise estimates for the uncompressed second and third order filters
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

open Thermal
variable {M : Setting}

def Setting.turner (M : Setting) (s : Cell L → ℝ) :=
  tilt M.x M.y cutEnergy (firstSum s M.J M.h)

def firstFee (n : ℕ) := unfiltered 1 n 36
def slowFee (n : ℕ) := slowBill cutEnergy 1 n 36
def turnFee (n : ℕ) := tiltBill cutEnergy 1 n 36

def rawFee₂ (n : ℕ) := |(1/2:ℝ)| *
  (bracketCost n * (firstFee (n+4) + slowFee (n+4)) * turnFee (n+4))

def rawFee₃ (n : ℕ) := |(1/6:ℝ)| * (bracketCost n *
  (bracketCost (n+4) * (firstFee (n+8) + firstFee (n+8) + slowFee (n+8)) * turnFee (n+8))
    * turnFee (n+4))

theorem turn_skew (M : Setting) (s : Cell L → ℝ) :
    star (M.turner s) = -M.turner s := generator_skew _ _ _ (first_herm s M.J M.h)

theorem as_quadratic (hx : Envelope p n X (d*u^3) 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    Envelope p n X (|d| * u^2) 1 :=
  hx.mono zero_le_one (mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hu hv (by decide))
    (pow_nonneg hu _) (abs_nonneg _)) le_rfl

theorem env_fixed (hx : Piece (p,false) 1 X (d*u)) (n : ℕ) :
    Envelope p n X (unfiltered 1 n d * u) 1 := by
  apply (fixed_piece hx n).mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold unfiltered; ring)

theorem bracket_turn (hx : Envelope p (n+4) X d 1) (ht : Scale.Small 1 (n+4) Y v) :
    Envelope p n (bracket X Y) (bracketCost n*d*v) 1 := by
  have hh : Envelope p (n+4) X d (↑(1:ℕ)) := by rw [Nat.cast_one]; exact hx
  simpa only [Nat.cast_one,one_pow,mul_one] using hh.bracket (by decide : 0 < 1) ht

namespace WeakField
variable (hM : WeakField M u) (hs : Slow s)
include hM hs

theorem first_env (p : Cell L) (n : ℕ) :
    Envelope p n (linearAt s M.J M.h p) (firstFee n*u) 1 :=
  env_fixed (linear_piece hM.weak hs p) n

theorem slow_cell (p : Cell L) (n : ℕ) :
    Envelope p n (slow M.x M.y cutEnergy (linearAt s M.J M.h p)) (slowFee n*u) 1 := by
  rw [slowFee,slowBill,mul_assoc]
  exact slow_env hM.hx hM.hy cutEnergy_pos (linear_piece hM.weak hs p) n

theorem turn_cells (n : ℕ) : Scale.Small 1 n (M.turner s) (turnFee n*u) := by
  refine ⟨fun p => tilt M.x M.y cutEnergy (linearAt s M.J M.h p),?_,?_⟩
  · rw [Setting.turner,firstSum,tilt,Frequency.generator,act_sum]
    rfl
  intro p
  rw [Nat.cast_one,turnFee,tiltBill,mul_assoc]
  exact tilt_env hM.hx hM.hy cutEnergy_pos (linear_piece hM.weak hs p) n

theorem raw_two (p : Cell L) (n : ℕ) :
    Envelope p n (rawTwo M.x M.y M.J M.h s p) (rawFee₂ n*u^2) 1 := by
  have hx := (hM.first_env hs p (n+4)).add (hM.slow_cell hs p (n+4))
  apply ((bracket_turn hx (hM.turn_cells hs _)).real (1/2)).mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold rawFee₂; ring)

theorem raw_three (p : Cell L) (n : ℕ) :
    Envelope p n (rawThree M.x M.y M.J M.h s p) (rawFee₃ n*u^3) 1 := by
  have hx := hM.first_env hs p (n+4+4)
  have hh := (hx.add hx).add (hM.slow_cell hs p _)
  have ht := bracket_turn hh (hM.turn_cells hs (n+4+4))
  apply ((bracket_turn ht (hM.turn_cells hs (n+4))).real (1/6)).mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold rawFee₃; ring)

end WeakField

end PlaneSpin
end Kitaev
