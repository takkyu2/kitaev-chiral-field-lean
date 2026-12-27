module

public import Chiral.AdjustedLocal

/-!
# Exactly fourth order Duhamel remainder for the full spatial drive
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

def kineticGain := filtered patchV cutEnergy 1 1
def extraRate (n : ℕ) := (extraCap/36^2) * localCost 1 n
def fourthRate := fourthCost (localCost 1) (filtered patchV cutEnergy 1 0) kineticGain +
  duration kineticGain (commuteCost (commuteCost extraRate kineticGain) kineticGain)
def remFee (n : ℕ) := 4*(|fourthRate n| * 36^4)

theorem remFee_nn (n : ℕ) : 0 ≤ remFee n := by unfold remFee; positivity

namespace Setting
variable (M)

def extraSum (s : Cell L → ℝ) := ∑ p, M.extra s p
def tailTerm (s : Cell L → ℝ) :=
  fourth (exactH L M.x M.y 0) (firstSum s M.J M.h) (M.turner s) +
    Frequency.tail (M.turner s) (b₂ (M.extraSum s) (M.turner s)) 1

theorem tail_herm (hL : 2 ≤ L) (s : Cell L → ℝ) : (M.tailTerm s).IsHermitian := by
  have hu := turn_skew M s
  have hh := static_all M.x M.y L
  have hv := first_herm s M.J M.h
  have ht : (M.extraSum s).IsHermitian := herm_sum fun p => (M.stable_extra hL s p).1
  have he {X : Obs L} (hX : X.IsHermitian) : (b₂ X (M.turner s)).IsHermitian :=
    bracket_symm hu (bracket_symm hu hX)
  exact ((tail_symm hu (bracket_symm hu (bracket_symm hu (he hh))) 3).add
    (tail_symm hu (bracket_symm hu (he hv)) 2)).add (tail_symm hu (he ht) 1)

end Setting

namespace WeakField
variable (hM : WeakField M u) (hs : Slow s)
include hM hs

theorem extra_order : Propagation.Order (M.extraSum s) extraRate (36*u) 2 := by
  have ha : Layer (M.extraSum s) 1 (extraCap*u^2) :=
    ⟨M.extra s,rfl,hM.extra_piece hs⟩
  exact ha.rapid.mono fun p => le_of_eq (by unfold extraRate localCost; ring)

theorem tail_order : Propagation.Order (M.tailTerm s) fourthRate (36*u) 4 := by
  have ha := static_all M.x M.y L
  have hv := bare_speed hM.hx hM.hy L
  have hd := chosen_diag M.x M.y L
  have hl := first_layer hM.weak hs
  have hu := full_orders ha hv hd cutEnergy_pos hl (first_herm _ _ _) hM.small
  obtain ⟨_,hg,hr⟩ := hl.first_filters ha hv hd cutEnergy_pos hM.small
  have ht := ((hM.extra_order hs).comm hg).comm hg
  exact hu.2.2.2.2.2.add (ht.tail (turn_skew M s) hr 1)

theorem remainder_cells (hL : 2 ≤ L) (n : ℕ) :
    ∃ Y : Cell L → Obs L, M.tailTerm s = ∑ p, Y p ∧ (∀ p, (Y p).IsHermitian) ∧
      ∀ m ≤ n, ∀ p, Envelope p m (Y p) (remFee n*u^4) 1 := by
  obtain ⟨Y,he,hh,ht⟩ := herm_cells (M.tail_herm hL s) (rapid_cells (hM.tail_order hs) n)
  refine ⟨Y,he,hh,fun m hm p => ?_⟩
  apply ((ht p).sharpen zero_le_one hm).mono zero_le_one _ le_rfl
  have hv := mul_le_mul_of_nonneg_right (le_abs_self (fourthRate n))
    (by positivity : 0 ≤ (36*u)^4)
  unfold remFee
  linarith only [hv]

end WeakField

end PlaneSpin
end Kitaev
