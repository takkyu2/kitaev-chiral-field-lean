module

public import Chiral.UnitLevels

/-!
# Common bounds for physical bandwidth, local operators and connected correlations
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep

namespace Input
variable (Q : Input)
def gap := 3/4*Q.refGap
def rate := min (Thermal.exponent Q.model.drive.speed Q.gap) (Q.model.drive.rate Q.gap)
def cost := Q.model.drive.cost Q.gap
def front := Thermal.factor Q.model.drive.scale Q.gap+12*Q.cost
def bound := |4*Q.model.drive.bill*Q.cost| + |Q.cost| + |Q.front| + 1

theorem bound_pos : 0 < Q.bound := by unfold bound; positivity
theorem bound_width : 4*Q.model.drive.bill*Q.cost ≤ Q.bound := by
  apply (le_abs_self _).trans
  unfold bound
  linarith only [abs_nonneg Q.cost,abs_nonneg Q.front]
theorem bound_cost : Q.cost ≤ Q.bound := by
  apply (le_abs_self _).trans
  unfold bound
  linarith only [abs_nonneg (4*Q.model.drive.bill*Q.cost),abs_nonneg Q.front]
theorem bound_front : Q.front ≤ Q.bound := by
  apply (le_abs_self _).trans
  unfold bound
  linarith only [abs_nonneg (4*Q.model.drive.bill*Q.cost),abs_nonneg Q.cost]

theorem rate_le : Q.rate ≤ Q.model.drive.rate Q.gap := min_le_right _ _

theorem decay_le (hc : 0 ≤ Q.cost) (L : ℕ) :
    Q.cost*Real.exp (-(Q.model.drive.rate Q.gap*L)) ≤ Q.bound*Real.exp (-(Q.rate*L)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right Q.rate_le (Nat.cast_nonneg L)))) hc |>.trans
    (mul_le_mul_of_nonneg_right Q.bound_cost (Real.exp_pos _).le)
end Input

theorem Range.width_le (h : Range Q q) (hL : 2 ≤ L) (hc : 0 ≤ Q.cost) :
    Q.unit*(2*Q.model.drive.bill*L^2*(Q.cost*Real.exp (-(Q.model.drive.rate Q.gap*L)))) ≤
      Q.bound*Q.energy*L^2*Real.exp (-(Q.rate*L)) := by
  have hb : 0 ≤ Q.model.drive.bill := (Q.model.drive.regular hL).nonneg
  have he := h.pos
  have hu : Q.unit ≤ 2*Q.energy := by
    rw [Input.unit_eq h.pos]
    linarith only [mul_le_mul_of_nonneg_left h.den.2 he.le]
  have hd := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right Q.rate_le (Nat.cast_nonneg (α := ℝ) L)))
  apply le_trans (b := 2*Q.energy*(2*Q.model.drive.bill*L^2*(Q.cost*Real.exp (-(Q.rate*L)))))
  · have := h.physical_pos
    gcongr
  rw [show 2*Q.energy*(2*Q.model.drive.bill*L^2*(Q.cost*Real.exp (-(Q.rate*L)))) =
    (4*Q.model.drive.bill*Q.cost)*Q.energy*L^2*Real.exp (-(Q.rate*L)) by ring]
  gcongr
  exact Q.bound_width

end WeakSpin
end Kitaev
