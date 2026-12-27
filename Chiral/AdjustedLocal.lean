module

public import Chiral.RawLocal

/-!
# Local bound on the full averaged source, including pieces killed by the flux projection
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

def adjustedCost (n : ℕ) :=
  rawFee₂ n+(|rawFee₃ n|+balanceCost n)+unfiltered 1 n deductCap
def outerCost (n : ℕ) := blurCost n * adjustedCost n

namespace WeakField
variable (hM : WeakField M u) (hs : Slow s)
include hM hs

theorem adjusted_cell (p : Cell L) (n : ℕ) :
    Envelope p n (adjusted M.x M.y M.J M.h s p) (adjustedCost n*u^2) 1 := by
  have ha := hM.raw_two hs p n
  have hb := as_quadratic (hM.raw_three hs p n) hM.nn hM.one
  have hc := balance_env hM.hx hM.hy hs p n
  have hd := env_fixed (hM.deduct_piece hs p) n
  have ht := (hc.real (Coupled.product M.h)).mono zero_le_one
    (show |Coupled.product M.h| * balanceCost n ≤ balanceCost n*u^2 by
      rw [mul_comm (balanceCost n)]
      exact mul_le_mul_of_nonneg_right (hM.weak.product.trans hM.cube_sq) hc.nn) le_rfl
  rw [adjustedCost,add_mul,add_mul,add_mul]
  exact (ha.add (hb.sub ht)).sub hd

theorem outer_cell (p : Cell L) (n : ℕ) :
    Envelope p n (cellBlur M.x M.y (adjusted M.x M.y M.J M.h s) p) (outerCost n*u^2) 1 := by
  rw [outerCost,mul_assoc]
  exact cell_env hM.hx hM.hy (fun q => hM.adjusted_cell hs q n) p

end WeakField

namespace Setting
variable (M)

def commCell (s : Cell L → ℝ) (p : Cell L) := bracket (M.extra s p) (M.turner s)

theorem comm_herm (hL : 2 ≤ L) (s : Cell L → ℝ) (p : Cell L) :
    (M.commCell s p).IsHermitian := herm_anti (M.stable_extra hL s p).1 (turn_skew M s)

theorem comm_off (hL : 2 ≤ L) (hl : Even L) (s : Cell L → ℝ) (p : Cell L) :
    flat L * M.commCell s p * flat L = 0 := by
  have hu : flat L * M.turner s * flat L = 0 :=
    act_flat (static_all M.x M.y L) (chosen_diag _ _ _) (base_flat _ _) (first_off hl s M.J M.h) _
  have he := (M.stable_extra hL s p).2
  rw [commCell,bracket,mul_sub,sub_mul,← mul_assoc,he.symm.eq,mul_assoc (M.extra s p),
    mul_assoc (M.extra s p),hu,mul_zero,← mul_assoc (flat L),mul_assoc _ (M.extra s p),
    he.eq,← mul_assoc,hu,zero_mul,sub_self]

end Setting

def commFee (n : ℕ) := bracketCost n * unfiltered 1 (n+4) extraCap * turnFee (n+4)

theorem WeakField.comm_cell (hM : WeakField M u) (hs : Slow s) (p : Cell L) (n : ℕ) :
    Envelope p n (M.commCell s p) (commFee n*u^3) 1 := by
  apply (bracket_turn (env_fixed (hM.extra_piece hs p) (n+4))
    (hM.turn_cells hs (n+4))).mono zero_le_one _ le_rfl
  exact le_of_eq (by unfold commFee; ring)

end PlaneSpin
end Kitaev
