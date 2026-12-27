module

public import Chiral.RoundMass

/-!
# Power law for slow drives without an auxiliary scale in the statement
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal
open scoped MatrixOrder

open Topology
variable {N n l j k m : ℕ} {a b c d x y κ u v w : ℝ} {P : Plan} {M : Setting}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H R : Obs L} {V X Y : Cell L → Obs L}
variable {D : Frame (Space L)} {s : Cell L → ℝ}
variable {r τ η z q : ℝ}

open FinalStep

theorem small_drive (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ M : Setting, ∀ u : ℝ,
    WeakField M u → u ≤ c*z^((1:ℝ)/r) → NearModel M.ax M.ay M.mass →
    z ≤ bulkGap M.ax M.ay M.mass →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      SlowGap (M.drive.path : SitePath L) (3/4*bulkGap M.ax M.ay M.mass) ∧
      ∀ s : Cell L → ℝ, Slow s →
        |spacing (put M.drive.path s)-bulkGap M.ax M.ay M.mass| ≤
          C*z^τ * bulkGap M.ax M.ay M.mass := by
  obtain ⟨P,ha,hT⟩ := choose_plan hr ht he
  refine ⟨P.factor,by unfold Plan.factor; positivity,?_⟩
  filter_upwards [P.round ha hT P.full_drive c] with z hz
  intro M u hM hu hm hg
  obtain ⟨N,hd,h,hg',he',hu'⟩ := hz
  have hh := hu.trans hu'
  have hw : WeakField M (P.amplitude N) :=
    ⟨hM.hx,hM.hy,⟨hM.weak.1.trans hh,fun a => (hM.weak.2 a).trans hh⟩,
      hM.bare.trans (pow_le_pow_left₀ hM.nn hh _),P.weak_scale h⟩
  filter_upwards [hd M hw hm (hg'.trans hg)] with L hL
  intro inst hl
  obtain ⟨hs,hs'⟩ := hL hl
  exact ⟨hs,fun s h₀ => (hs' s h₀).trans (mul_le_mul_of_nonneg_right he'
    (gap_positive hm.hx hm.hy hm.mass).le)⟩

end Schedule
end Kitaev
