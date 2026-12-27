module

public import Chiral.UnitLevels

/-!
# Uniform slow-profile lower bound and relative error in the original energy units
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

namespace Chosen
variable (h : Chosen Q q c r τ)
include h

theorem positive : 0 < Q.M := h.M_pos h.nz

theorem ref_pos : 0 < Q.refGap := h.nz.trans_le h.floor

theorem start : explicitRegime Q.model.drive.base Q.model.drive.mass := by
  change (0:ℝ) < 1 ∧ Near (Q.model.ax/1) ∧ Near (Q.model.ay/1) ∧ Q.model.mass ≠ 0 ∧
    |Q.model.mass/1| ≤ Patch.maxMass 80
  simp only [div_one]
  exact ⟨zero_lt_one,h.ref.hx,h.ref.hy,h.ref.mass,h.ref.small⟩

theorem scale_formula : Q.unit*Q.refGap = Q.energy * Q.predicted := by
  rw [Input.unit_eq h.pos,Input.predicted,mul_assoc]

theorem scale_error (hc : 0 < c) :
    |Q.unit*Q.refGap-Q.M| ≤ price c r * |Q.z| ^ τ * Q.M := by
  have hz : |Q.z| ≤ Q.leadingMass := by linarith only [h.leading_bound.1,h.nz]
  have hu := h.error.trans (mul_le_mul_of_nonneg_left hz
    (mul_nonneg (price_pos hc r).le (Real.rpow_nonneg (abs_nonneg _) _)))
  rw [h.scale_formula,Input.M,← mul_sub,abs_mul,abs_of_pos h.pos]
  exact (mul_le_mul_of_nonneg_left hu h.pos.le).trans_eq (by ring)

theorem low_drive (hL : 2 ≤ L) (hd : Driven Q C τ L) (hs : Slow s) :
    Q.M/2 ≤ spacing (Q.path s) := by
  rw [h.physical_gap hL hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd.1 s hs) h.physical_pos.le)
  rw [show Q.unit*(3/4*Q.refGap) = 3/4*(Q.unit*Q.refGap) by ring,h.scale_formula]
  have hh := mul_le_mul_of_nonneg_left h.lower h.pos.le
  unfold Input.M
  have hh' := h.positive
  unfold Input.M at hh'
  linarith only [hh,hh']

theorem near_drive (hc : 0 < c) (hC : 0 < C) (hL : 2 ≤ L) (hd : Driven Q C τ L)
    (hs : Slow s) :
    |spacing (Q.path s)-Q.M| ≤ (2*C+price c r) * |Q.z| ^ τ * Q.M := by
  apply (abs_sub_le _ (Q.unit*Q.refGap) _).trans
  rw [add_mul,add_mul]
  apply add_le_add _ (h.scale_error hc)
  rw [h.physical_gap hL hs,← mul_sub,abs_mul,abs_of_pos h.physical_pos]
  apply (mul_le_mul_of_nonneg_left (hd.2 s hs) h.physical_pos.le).trans
  have hu : Q.unit*Q.refGap ≤ 2*Q.M := by
    rw [h.scale_formula,Input.M]
    linarith only [mul_le_mul_of_nonneg_left h.upperGap h.pos.le]
  have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg Q.z) τ))
  linarith only [hh]

theorem endpoint (hc : 0 < c) (hC : 0 < C) (hL : 2 ≤ L) (hd : Driven Q C τ L) :
    Q.M/2 ≤ spacing (Q.H L) ∧
    |spacing (Q.H L)-Q.M| ≤ (2*C+price c r) * |Q.z| ^ τ * Q.M := by
  rw [← h.end_eq]
  exact ⟨h.low_drive hL hd (unit_slow L),h.near_drive hc hC hL hd (unit_slow L)⟩

end Chosen

end WeakSpin
end Kitaev
