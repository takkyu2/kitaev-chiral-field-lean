module

public import Chiral.FieldRamp

/-!
# The spatial gap directly from the physical coupling inequalities
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Thermal
open scoped MatrixOrder


/-- The hypothesis of Drive.reduce is a conclusion for the microscopic input.
The same side threshold works for all admissible spatial profiles. -/
theorem slow_gap {c r τ : ℝ} (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input, 0 < Q.energy → Window radius Q.axes →
      0 < Q.q → Q.q < δ → c*Q.q^r ≤ |signedMass cubic Q| →
      0 < 3/4*Q.refGap ∧ 0 < mixedMass cubic Q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
        SlowGap (Q.model.drive.path : SitePath L) (3/4*Q.refGap) ∧
        ∀ s : Cell L → ℝ, Slow s →
          Separated (rampH Q Q.model.ax Q.model.ay Q.model.mass Q.model.drive.second s)
            (mixedMass cubic Q) (A * |signedMass cubic Q|^τ) := by
  obtain ⟨C,hC,hh⟩ := field_scale hc hr ht he
  obtain ⟨δ,hδ,hf⟩ := small_interval hh
  refine ⟨2*C+price c r,δ,add_pos (mul_pos two_pos hC) (price_pos hc r),hδ,?_⟩
  intro Q hk hx hq hq' hz
  have hu : signedMass cubic Q = Q.z := Q.bare_formula.symm
  rw [hu] at hz
  rw [mixedMass,hu]
  obtain ⟨h,hd⟩ := hf Q.q hq hq' Q hk hx le_rfl hz
  refine ⟨mul_pos (by norm_num) h.ref_pos,h.positive,?_⟩
  filter_upwards [hd,(h.spin_phase hc hC hd).2] with L hL hs
  intro inst hl
  refine ⟨(hL hl).1,?_⟩
  intro s hslow
  rw [h.all_ramps]
  exact hs hl s hslow

/-- Nonzero magnetic components break every microscopic plaquette conservation law. -/
theorem broken_flux {L : ℕ} [NeZero L] (hL : 2 ≤ L) (Q : Input)
    (hp : Coupled.product Q.h ≠ 0) (p : Cell L) :
    ¬ Commute (Q.H L) (W p) := by
  intro h
  have hh := ((spinH_flux_iff hL Q.K Q.J Q.h Q.κ p).mp h).2
  exact hp (by simp [hh,Coupled.product])

end Claim
end Kitaev
