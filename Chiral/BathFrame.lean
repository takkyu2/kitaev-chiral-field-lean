module

public import Chiral.BathGram

/-!
# Finite CAR frame on the spin space, including both leakage modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

abbrev Ladder (d : Type) := ℕ → Op d

def channelId (j : ℕ) := decide (15 ≤ j)
def depth (j : ℕ) := if j < 15 then j else j-15
def stepA (ch : Bool → Chain) (j : ℕ) := (ch (channelId j)).α (depth j)
def stepB (ch : Bool → Chain) (j : ℕ) := (ch (channelId j)).β (depth j)
def stepC (ch : Bool → Chain) (j : ℕ) := (ch (channelId j)).γ (depth j)

def interior (i : ℕ) : Bool := decide (i < 30 ∧ i ≠ 14 ∧ i ≠ 29)

def transfer (ch : Bool → Chain) (D : Ladder d) (j : ℕ) :=
  scalar (stepA ch j) • D j + scalar (stepB ch j) • D (j+1) + scalar (stepC ch j) • D (j-1)

def port (D : Ladder d) :=
  scalar plusChain.first • star (D 0) + scalar minusChain.first • D 15

def center (D : Ladder d) := port D + star (port D)

structure Moving (ch : Bool → Chain) (T R P : Op d) (D : Ladder d) : Prop where
  mixed : ∀ i < 30, ∀ j < 30, anti (star (D i)) (D j) = if i = j then 1 else 0
  skew : ∀ i j, anti (D i) (D j) = 0
  vacuum : ∀ i, star (D i) * R = 0
  sector : ∀ i, Commute (D i) P
  norm : ∀ i < 30, ‖D i‖ ≤ 1
  rate : ∀ i < 30, ‖action T (D i)‖ ≤ 6
  approx : ∀ i, interior i = true → ‖action T (D i) - transfer ch D i‖ ≤ 1 / 10^9

abbrev Frame (T R P : Op d) (D : Ladder d) := Moving chain T R P D

def ladder (C : Cell L → Op d) (q : Bool → Family) (i : ℕ) :=
  lift C (channelId i) (q (channelId i) (depth i))

variable {C : Cell L → Op d} {q : Bool → Family} {T P R : Op d}

theorem depth_lt {i : ℕ} (hi : i < 30) : depth i < 15 := by unfold depth; split <;> omega

theorem label_inj {i j : ℕ} (h : channelId i = channelId j) : depth i = depth j ↔ i = j := by
  simp only [channelId,decide_eq_decide] at h
  unfold depth
  split <;> split <;> omega

theorem ladder_car (h : Modes T R P C) (hq : ∀ s, Basis L s (q s)) {i j : ℕ}
    (hi : i < 30) (hj : j < 30) :
    anti (star (ladder C q i)) (ladder C q j) = if i = j then 1 else 0 := by
  rw [ladder,ladder,h.car_lift,signed_eq]
  split
  next hs =>
    rw [hs,(hq _).ortho _ (depth_lt hi) _ (depth_lt hj)]
    simp [label_inj hs]
  next hs =>
    exact (ite_eq_right (show i ≠ j from fun h => hs (congrArg channelId h))).symm

omit [Fintype d] [DecidableEq d] in
theorem ladder_transfer (C : Cell L → Op d) (q : Bool → Family) {i : ℕ}
    (hi : interior i = true) :
    transfer chain (ladder C q) i = lift C (channelId i)
      ((chain (channelId i)).applyRow (q (channelId i)) (depth i)) := by
  simp only [interior,decide_eq_true_eq] at hi
  have hp : channelId (i+1) = channelId i := by
    simp only [channelId,decide_eq_decide]; omega
  have hn : depth (i+1) = depth i + 1 := by unfold depth; split <;> split <;> omega
  simp only [transfer,ladder,stepA,stepB,stepC,Chain.applyRow,lift_add,lift_real,hp,hn]
  by_cases hz : i = 15
  · subst i
    have he : (chain (channelId 15)).γ (depth 15) = 0 := by rfl
    simp only [he,scalar,Int.cast_zero,zero_div,zero_smul]
  have he : channelId (i-1) = channelId i := by
    simp only [channelId,decide_eq_decide]; omega
  have hm : depth (i-1) = depth i - 1 := by unfold depth; split <;> split <;> omega
  rw [he,hm]

theorem frame (h : Modes T R P C) (hq : ∀ s, Basis L s (q s)) :
    Frame T R P (ladder C q) where
  mixed _ hi _ hj := ladder_car h hq hi hj
  skew _ _ := h.skew_lift _ _ _ _
  vacuum _ := h.vac_make _
  sector _ := h.fixed_make _
  norm i hi := (h.norm_lift _ _).trans_eq ((hq _).ortho.size_eq (depth_lt hi))
  rate i hi := (h.norm_action _ _).trans_eq (by rw [(hq _).ortho.size_eq (depth_lt hi),mul_one])
  approx i hi := by
    have hd : depth i < 14 := by
      simp only [interior,decide_eq_true_eq] at hi
      unfold depth
      split <;> omega
    rw [ladder_transfer C q hi,ladder,h.evolve_lift,← lift_sub]
    exact (h.norm_lift _ _).trans ((hq _).action _ hd)

end Bath

end Defect
end Kitaev
