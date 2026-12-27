module

public import Chiral.SpatialBand
public import Chiral.ProfileSheets
public import Chiral.FieldChern

/-!
# The chiral spin phase along all admissible profiles
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {B : Triple}
variable {a b c d e g u v x y z q r τ η β M : ℝ}
variable {Q : Input} {C F : ℝ} {s : Cell L → ℝ}
open Topology FinalStep

open Continuation Effective Claim
variable {j : unitInterval} {A : unitInterval → Obs L}

/-- The very same reference as in the physical phase, now controlling every
time and every spatially stopped path, with one set of constants. -/
theorem Chosen.spatial (h : Chosen Q q c r τ) (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) :
    Spatial Q Q.M ((2*C+price c r) * |Q.z| ^ τ) Q.z := by
  refine ⟨h.positive,_,_,_,_,h.direction,line_of_mass h.ref.hx h.ref.hy h.direction,
    h.realizes hd,h.profile_limit,Q.spatialRate,Q.spatialBound,Q.budget,h.spatial_rate hd,
    Q.spatial_pos,Q.budget_nn,?_⟩
  filter_upwards [hd,(h.spin_phase hc hC hd).2,
    eventually_ge_atTop (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass)] with L hL hS hcut
  intro inst hl s hs
  have hh := hL hl
  refine ⟨profile_continuous _ _ _ _ _ s,(profile_start hs).trans (h.toRange.start L),
    profile_end hs,h.profile_transport (size_ge hcut) hh hs,h.profile_sheets hl hcut hs,?_⟩
  intro t
  change SpinBand (Q.profile s t) _ _ _ ∧ Separated (Q.profile s t) _ _
  rw [h.on_profile]
  have ht := stop_slow hs t
  exact ⟨(h.spatial_band hcut hl hh ht).2,hS hl _ ht⟩

theorem all_profiles (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
    ∀ Q : Input, 0 < Q.energy → Window radius Q.axes → Q.q ≤ q → c*q^r ≤ |Q.z| →
      Spatial Q Q.M (A * |Q.z| ^ τ) Q.z := by
  obtain ⟨C,hC,hh⟩ := field_scale hc hr ht he
  obtain ⟨δ,hδ,hs⟩ := small_interval hh
  refine ⟨_,δ,add_pos (mul_pos (by norm_num : (0:ℝ)<2) hC) (price_pos hc r),hδ,?_⟩
  intro q hq hq' Q hK hX hb hz
  obtain ⟨h,hd⟩ := hs q hq hq' Q hK hX hb hz
  exact h.spatial hc hC hd

end WeakSpin
end Kitaev
