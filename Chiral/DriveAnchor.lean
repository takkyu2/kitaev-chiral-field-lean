module

public import Chiral.GateLocal

/-!
# The Hermitian source seen by each step of the gap iteration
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

open Schedule

def sourceRate (n : ℕ) := outerCost n+(|commFee n| + |switchFee n|)
def anchorRate (n : ℕ) := |sourceRate n|

namespace Setting
variable (M)

def sourceCell (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :=
  cellBlur M.x M.y (adjusted M.x M.y M.J M.h s) p +
    (M.commCell s p + M.switch D s p)

theorem source_herm (hL : 2 ≤ L) (D : Frame (Space L)) (s : Cell L → ℝ) (p : Cell L) :
    (M.sourceCell D s p).IsHermitian :=
  (cell_herm (adjusted_herm M hL s) _ _ _).add
    ((M.comm_herm hL s p).add (switch_herm M D s p))

theorem source_flat (hL : 2 ≤ L) (hl : Even L)
    (hd : Diagonalizes (exactH L M.ax M.ay M.mass) D) (s : Cell L → ℝ) (p : Cell L) :
    flat L * M.sourceCell D s p * flat L =
      flat L * cellBlur M.x M.y (adjusted M.x M.y M.J M.h s) p * flat L := by
  simp only [sourceCell,mul_add,add_mul,M.comm_off hL hl,switch_off hL hl hd,add_zero]

end Setting

namespace WeakField
variable (hM : WeakField M u) (hs : Slow s) (hm : NearModel M.ax M.ay M.mass)
variable (hd : Diagonalizes (exactH L M.ax M.ay M.mass) D) (hL : 2 ≤ L)
include hM hs hm hd hL

theorem source_cell (p : Cell L) (n : ℕ) :
    Envelope p n (M.sourceCell D s p) (anchorRate n*u^2) 1 := by
  have ha := hM.outer_cell hs p n
  have hb := as_quadratic (hM.comm_cell hs p n) hM.nn hM.one
  have hc := as_quadratic (hM.switch_cell hs hm hd hL p n) hM.nn hM.one
  apply (ha.add (hb.add hc)).mono zero_le_one _ le_rfl
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

end WeakField

theorem WeakField.anchor_tests (hM : WeakField M u) (hm : NearModel M.ax M.ay M.mass)
    {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε)
    (hshift : |M.ax-M.x|+|M.ay-M.y|+|M.mass| < δ) (r m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ (g : Gauge L) (P : Obs L),
    Slice g M.ax M.ay M.mass P → P ≠ 0 →
    ∀ D, Diagonalizes (exactH L M.ax M.ay M.mass) D →
    ∀ s : Cell L → ℝ, Slow s → Pass g M.x M.y P r (M.sourceCell D s)
      (testFee r m (anchorRate (m+6)) u δ ε) := by
  filter_upwards [test_bound hM.hx hM.hy hM.weak hM.one hδ he (anchorRate (m+6)) r m,
    eventually_ge_atTop 2] with L ht hL
  intro inst hl g P hp hn D hd s hs
  exact ht hl g P _ _ _ hm.hx hm.hy hm.mass (hm.small.trans (Patch.maxMass_le _)) hp hn
    hshift s hs _ (fun p => hM.source_cell hs hm hd hL p _) (M.source_flat hL hl hd s)

end PlaneSpin
end Kitaev
