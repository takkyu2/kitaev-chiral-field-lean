module

public import Chiral.FieldBand

/-!
# Three low states of the physical spin model throughout the cancellation regime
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

theorem separated_of (A : Obs L) (ha : 0 < a) (hl : a/2 ≤ spacing A)
    (he : |spacing A-a| ≤ e*a) : Separated A a e := by
  refine ⟨hl,?_⟩
  change |spacing A/a-1| ≤ e
  rwa [div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]

theorem Separated.increase {A : Obs L} (h : Separated A a e) (hf : e ≤ F) :
    Separated A a F := ⟨h.1,h.2.trans hf⟩

def SpinPhase (Q : Input) (e : ℝ) : Prop :=
  0 < Q.M ∧ ∃ a F : ℝ, 0 < a ∧ 0 < F ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    SpinBand (Q.H L) Q.energy a F ∧ Separated (Q.H L) Q.M e

theorem SpinPhase.increase (h : SpinPhase Q e) (hf : e ≤ F) : SpinPhase Q F := by
  obtain ⟨hp,a,b,ha,hb,hh⟩ := h
  refine ⟨hp,a,b,ha,hb,?_⟩
  filter_upwards [hh] with L hL
  intro inst hl
  exact ⟨(hL hl).1,(hL hl).2.increase hf⟩

theorem Chosen.spin_phase (h : Chosen Q q c r τ) (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) :
    SpinPhase Q ((2*C+price c r) * |Q.z| ^ τ) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ s : Cell L → ℝ, Slow s →
      Separated (Q.path s) Q.M ((2*C+price c r) * |Q.z| ^ τ) := by
  refine ⟨⟨h.positive,Q.rate,Q.bound,h.rate_pos hd,Q.bound_pos,?_⟩,?_⟩
  · filter_upwards [hd,eventually_ge_atTop (sizeCut Q.model.drive.base Q.model.drive.mass)]
      with L hL hs
    intro inst hl
    have hh := h.endpoint hc hC (size_ge hs) (hL hl)
    exact ⟨(h.spin_band hs hl (hL hl)).2,separated_of _ h.positive hh.1 hh.2⟩
  filter_upwards [hd,eventually_ge_atTop 2] with L hL h₂
  intro inst hl s hs
  exact separated_of _ h.positive (h.low_drive h₂ (hL hl) hs) (h.near_drive hc hC h₂ (hL hl) hs)

/-- No reference-model or spectral assumptions. The uniform constants precede
the anisotropic exchange, field, Heisenberg exchange and explicit chirality. -/
theorem spin_phase (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
    ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q → c*q^r ≤ |Q.z| →
    SpinPhase Q (C * |Q.z| ^ τ) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ s : Cell L → ℝ, Slow s →
      Separated (Q.path s) Q.M (C * |Q.z| ^ τ) := by
  obtain ⟨C,hC,hh⟩ := field_scale hc hr ht he
  obtain ⟨δ,hδ,hs⟩ := small_interval hh
  refine ⟨_,δ,add_pos (mul_pos (by norm_num : (0:ℝ)<2) hC) (price_pos hc r),hδ,?_⟩
  intro q hq hq' Q hK hX hb hz
  obtain ⟨h,hd⟩ := hs q hq hq' Q hK hX hb hz
  exact h.spin_phase hc hC hd

end WeakSpin
end Kitaev
