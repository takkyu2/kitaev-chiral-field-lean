module

public import Chiral.RoadSheets
public import Chiral.PureSpin

/-!
# An unconditional bulk index for the microscopic spin model including cancellations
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
open Continuation
variable {m : ℝ} {T : SitePath L} {A : unitInterval → Obs L}
open Effective
variable {σ : ℝ} {G : Frame (Space L)} {d : ℕ → ℝ} {j : unitInterval}

def Realization (Q : Input) (x y m : ℝ) (B : Triple) : Prop :=
  0 < Q.unit ∧ Near x ∧ Near y ∧ BulkLimit Q x y m B ∧
  ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      let M := homotopy Q x y m B L
      Continuous M ∧ M 0 = Q.unit • exactH L x y m ∧ M 1 = Q.H L ∧
      (∀ s : Cell L → ℝ, Slow s →
        (rampH Q x y m B s).IsHermitian ∧
        Q.M/2 ≤ E (rampH Q x y m B s) 4 - E (rampH Q x y m B s) 3) ∧
      (∃ A, Follows M A d) ∧ Sheets (occupied x y m) M

def ChiralPhase (Q : Input) (σ : ℝ) : Prop :=
  ∃ (x y m : ℝ) (B : Triple), 0 < m * σ ∧ Effective.line x y m σ ∧ Realization Q x y m B

theorem Chosen.realizes (h : Chosen Q q c r τ)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) :
    Realization Q Q.model.ax Q.model.ay Q.model.mass Q.response := by
  refine ⟨h.physical_pos,h.ref.hx,h.ref.hy,h.bulk_limit,Q.budget,Q.budget_nn,?_⟩
  filter_upwards [hd,eventually_ge_atTop (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass)]
    with L hL hs
  intro inst hl
  have h₂ := size_ge hs
  obtain ⟨A,hA,_⟩ := h.transport h₂ (hL hl)
  refine ⟨homotopy_continuous _ _ _ _ _ _,h.toRange.start L,h.toRange.stop L,?_,⟨A,hA⟩,h.sheets hl hs⟩
  intro s hslow
  rw [Input.response,h.all_ramps]
  exact ⟨Q.herm_path h₂ hslow,h.low_drive h₂ (hL hl) hslow⟩

theorem Chosen.chiral (h : Chosen Q q c r τ)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) : ChiralPhase Q Q.z :=
  ⟨_,_,_,_,h.direction,line_of_mass h.ref.hx h.ref.hy h.direction,h.realizes hd⟩

theorem with_chern (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
    ∀ Q : Input, 0 < Q.energy → Around Q.axes → Q.q ≤ q → c*q^r ≤ |Q.z| →
      SpinPhase Q (C * |Q.z| ^ τ) ∧ ChiralPhase Q Q.z := by
  obtain ⟨C,hC,hh⟩ := field_scale hc hr ht he
  obtain ⟨δ,hδ,hs⟩ := small_interval hh
  refine ⟨_,δ,add_pos (mul_pos (by norm_num : (0:ℝ)<2) hC) (price_pos hc r),hδ,?_⟩
  intro q hq hq' Q hK hX hb hz
  obtain ⟨h,hd⟩ := hs q hq hq' Q hK hX hb hz
  exact ⟨(h.spin_phase hc hC hd).1,h.chiral hd⟩

end WeakSpin
end Kitaev
