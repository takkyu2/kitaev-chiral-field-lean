module

public import Chiral.BareGap
public import Chiral.MassPower

/-!
# A single small-coupling threshold for all slow drives and the sign of the mass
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

open FinalStep

def price (c r : ℝ) := gapCap*allowance c r^4

theorem price_pos (hc : 0 < c) (r : ℝ) : 0 < price c r :=
  mul_pos gapCap_pos (pow_pos (allowance_pos hc r) _)

structure Chosen (Q : Input) (q c r τ : ℝ) : Prop extends Range Q q where
  nz : 0 < |Q.z|
  ref : NearModel Q.model.ax Q.model.ay Q.model.mass
  direction : 0 < Q.model.mass * Q.z
  floor : |Q.z| ≤ Q.refGap
  lower : 3/4 * Q.leadingMass ≤ Q.predicted
  upperGap : Q.predicted ≤ 2*Q.leadingMass
  error : |Q.predicted-Q.leadingMass| ≤ price c r * |Q.z| ^ τ * |Q.z|

theorem chosen (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q →
      c*q^r ≤ |Q.z| → Chosen Q q c r τ := by
  have hr₀ : 0 < r := by linarith
  have hs : ∀ᶠ z : ℝ in 𝓝[>] 0, z ≤ 1 ∧ price c r*z^τ ≤ 1 ∧
      coeffLip*allowance c r^4*z^τ ≤ 1/2 :=
    ((eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds).and
      ((small_power ht _ zero_lt_one).and (small_power ht _ (by norm_num)))
  filter_upwards [self_mem_nhdsWithin,eventually_tiny.filter_mono nhdsWithin_le_nhds,
    (small_from_z hs).filter_mono nhdsWithin_le_nhds] with q hq hδ hs'
  intro Q hK hX hu hz
  change 0 < q at hq
  have h : Range Q q := ⟨hK,hX,hu,hδ.small⟩
  have hn := (mul_pos hc (Real.rpow_pos_of_pos hq r)).trans_le hz
  obtain ⟨hz₁,hp,hm⟩ := hs' Q h hn
  have hj := cancel_fourth hc hr₀ he hq.le hn hz₁ hz
  have ha : |Q.predicted-Q.leadingMass| ≤ price c r * |Q.z| ^ τ * |Q.z| := by
    apply (h.gap_error hδ).trans
    exact (mul_le_mul_of_nonneg_left hj gapCap_pos.le).trans_eq (by unfold price; ring)
  have hb : |Q.den*Q.model.mass-Q.z| ≤ |Q.z|/2 := by
    apply h.fourth.trans
    apply (mul_le_mul_of_nonneg_left hj coeffLip_pos.le).trans
    linarith only [mul_le_mul_of_nonneg_right hm hn.le]
  have hd := h.sign hn hb
  have hm' := left_ne_zero_of_mul hd.ne'
  obtain ⟨h₁,h₂,h₃⟩ := h.predictions hn (ha.trans (mul_le_of_le_one_left hn.le hp))
  exact ⟨h,hn,h.small_reference hδ hm',hd,h₁,h₂,h₃,ha⟩

def Driven (Q : Input) (C τ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  SlowGap (Q.model.drive.path : SitePath L) (3/4*Q.refGap) ∧
  ∀ s : Cell L → ℝ, Slow s →
    |spacing (put Q.model.drive.path s)-Q.refGap| ≤ C * |Q.z| ^ τ * Q.refGap

/-- Coupling-dependent sizes, uniform in every slowly varying spatial profile. -/
theorem field_scale (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ Q : Input, 0 < Q.energy →
    Around Q.axes → Q.q ≤ q → c*q^r ≤ |Q.z| →
    Chosen Q q c r τ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L := by
  obtain ⟨C,hC,hs⟩ := small_drive hr ht he (2*allowance c r)
  refine ⟨C,hC,?_⟩
  filter_upwards [chosen hc hr ht he,(small_from_z hs).filter_mono nhdsWithin_le_nhds]
    with q hq hh
  intro Q hK hX hu hz
  have h := hq Q hK hX hu hz
  have hv := cancel_le hc (by linarith : 0 < r) h.nn h.nz.le hz
  exact ⟨h,hh Q h.toRange h.nz Q.model (2*q) h.normalized
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by norm_num)) h.ref h.floor⟩

end WeakSpin
end Kitaev
