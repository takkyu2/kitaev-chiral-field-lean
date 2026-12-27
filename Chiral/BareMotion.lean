module

public import Chiral.BareSize

/-!
# Tracking the Dirac nodes and the reference mass after normalization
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

structure Tiny (q : ℝ) : Prop where
  small : q ≤ 1/100
  shift : shiftCap*(2*q)^2 ≤ 1/10
  mass : massCap*(2*q)^3 ≤ Patch.maxMass 80

theorem eventually_tiny : ∀ᶠ q : ℝ in 𝓝 0, Tiny q := by
  have ht : Continuous (fun q : ℝ => shiftCap*(2*q)^2) := by fun_prop
  have hm : Continuous (fun q : ℝ => massCap*(2*q)^3) := by fun_prop
  filter_upwards [eventually_le_nhds (by norm_num : (0:ℝ)<1/100),
    ht.continuousAt.eventually (eventually_le_nhds (show shiftCap*(2*0)^2 < 1/10 by norm_num)),
    hm.continuousAt.eventually (eventually_le_nhds (show massCap*(2*0)^3 < Patch.maxMass 80 by
      simpa using Patch.maxMass_pos 80))] with q h ht' hm'
  exact ⟨h,ht',hm'⟩

def nodeCap := 80*(8*shiftCap+12)
def coneCap := 2*134832*(8*massCap)^3
def gapCap := coneCap + 12*coeffLip + 4*zCap*nodeCap

theorem nodeCap_pos : 0 < nodeCap := by have := shiftCap_nn; unfold nodeCap; positivity
theorem coneCap_pos : 0 < coneCap := by have := massCap_pos; unfold coneCap; positivity
theorem gapCap_pos : 0 < gapCap := by
  have := nodeCap_pos
  have := coneCap_pos
  have := coeffLip_pos
  have := zCap_pos
  unfold gapCap
  positivity

namespace Range
variable (h : Range Q q)
include h

theorem shift_node (ht : Tiny q) :
    Near Q.model.ax ∧ Near Q.model.ay := by
  have hh (x y : ℝ) (hx : |x-y| ≤ shiftCap*(2*q)^2) (hy : |y-1| ≤ 4*(1/40)) :
      Near x := by
    have h₁ := abs_le.mp (hx.trans ht.shift)
    have h₂ := abs_le.mp hy
    constructor <;> linarith
  exact ⟨hh _ _ h.normalized.shifts.1 (h.cube.ratio_error h.cube 0),
    hh _ _ h.normalized.shifts.2 (h.cube.ratio_error h.cube 1)⟩

theorem node_error (ht : Tiny q) :
    |Bloch.strength Q.model.ax Q.model.ay-nodeFactor Q.axes| ≤ nodeCap*q := by
  obtain ⟨ha,hb⟩ := h.shift_node ht
  have hc := h.near.cube
  apply (strength_move ha hb (hc.near 0) (hc.near 1)).trans
  rw [nodeCap,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hm : stepSize Q.model.x Q.model.y (ratio Q.axes 0) (ratio Q.axes 1) ≤ 12*q :=
    h.cube.ratios hc h.move
  have hx := abs_sub_le Q.model.ax Q.model.x (ratio Q.axes 0)
  have hy := abs_sub_le Q.model.ay Q.model.y (ratio Q.axes 1)
  have hh := h.normalized.shifts
  have hq : q^2 ≤ q := by nlinarith [h.nn,h.tiny]
  unfold stepSize at hm ⊢
  linarith only [hx,hy,hm,hh.1,hh.2,mul_le_mul_of_nonneg_left hq shiftCap_nn]

theorem small_reference (ht : Tiny q) (hm : Q.model.mass ≠ 0) :
    NearModel Q.model.ax Q.model.ay Q.model.mass :=
  ⟨(h.shift_node ht).1,(h.shift_node ht).2,hm,h.normalized.mass_bound.trans ht.mass⟩

theorem cone_error (ht : Tiny q) :
    |Q.predicted-Q.den*leading Q.model.ax Q.model.ay Q.model.mass| ≤ coneCap*q^4 := by
  obtain ⟨ha,hb⟩ := h.shift_node ht
  obtain ⟨hp,hu⟩ := gap_cubic ha hb Q.model.mass
  rw [Input.predicted,Input.refGap,← mul_sub,abs_mul,abs_of_pos h.den_pos,
    abs_sub_comm,abs_of_nonneg hp]
  have hv := pow_le_pow_left₀ (abs_nonneg _) h.normalized.mass_bound 3
  have hh := mul_le_mul h.den.2 (hu.trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))) hp (by norm_num)
  apply hh.trans
  have hq := pow_le_pow_of_le_one h.nn (by linarith [h.tiny]) (by decide : 4 ≤ 9)
  rw [show 2 * (134832 * (massCap*(2*q)^3)^3) = coneCap*q^9 by unfold coneCap; ring]
  exact mul_le_mul_of_nonneg_left hq coneCap_pos.le

end Range

end WeakSpin
end Kitaev
