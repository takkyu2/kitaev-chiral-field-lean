module

public import Chiral.EntranceBounds

/-!
# Uniform gap for every slow drive under explicit size inequalities on the couplings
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

namespace Plan

theorem Entrance.prepare (h : Entrance P N n) (hw : WeakField M (P.amplitude N))
    (hm : NearModel M.ax M.ay M.mass) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ s : Cell L → ℝ, Slow s →
      Prepared P N n M.ax M.ay M.mass (put M.drive.path s) := by
  filter_upwards [h.test hw hm,eventually_ge_atTop (2^246)] with L ht hL
  intro inst hl s hs
  have h₂ : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have hh : (exactH L M.ax M.ay M.mass).IsHermitian := spinH_hermitian h₂ _ _ _ _
  obtain ⟨D,hd⟩ := eigenbasis_exists hh
  obtain ⟨g,R,hR,hr⟩ := Soft.slice_choice hL hl hm.hx hm.hy hm.mass hm.small
  obtain ⟨Y,he,hy,hv⟩ := hw.remainder_cells hs h₂ n
  have hu := one_le_pow₀ h.base.one (n := 2)
  refine ⟨M.gate D s,M.sourceCell D s,Y,M.equivalence s D he,M.gate_herm _ _,
    Setting.gate_kills hm hl hL hd (P.gate_energy h.base) s,?_,
    ⟨M.source_herm h₂ _ _,?_,g,R,M.x,M.y,hR,hr,hw.hx,hw.hy,h.shift hw,ht hl g R hR hr D hd s hs⟩,
    hy,?_⟩
  · exact fun p => (hw.gate_cell hs hm hd h₂ p n).mono zero_le_one h.gate hu
  · exact fun m hm' p => ((hw.source_cell hs hm hd h₂ p n).sharpen zero_le_one hm').mono
      zero_le_one (mul_le_mul_of_nonneg_left h.anchor (by norm_num)) hu
  exact fun m hm' p => (hv m hm' p).mono zero_le_one h.fourth hu

open FinalStep

variable (P)

/-- The spectral spacing estimate holds simultaneously for every slow spatial path.
The torus threshold may depend on the couplings, but never on the profile. -/
theorem full_drive :
    ∀ᶠ N : ℕ in atTop, ∀ M : Setting, WeakField M (P.amplitude N) →
    NearModel M.ax M.ay M.mass → 16*P.g N ≤ bulkGap M.ax M.ay M.mass →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
      SlowGap (M.drive.path : SitePath L) (3/4*bulkGap M.ax M.ay M.mass) ∧
      ∀ s : Cell L → ℝ, Slow s →
        |spacing (put M.drive.path s)-bulkGap M.ax M.ay M.mass| ≤
          P.accuracy N * bulkGap M.ax M.ay M.mass := by
  obtain ⟨n,hest⟩ := P.estimate
  filter_upwards [hest,P.entrance n] with N hh hN
  intro M hM hm hg
  filter_upwards [hh.2 _ _ _ hm hg,hN.prepare hM hm,eventually_ge_atTop 2] with L ht hp h₂
  intro inst hl
  have he (s : Cell L → ℝ) (hs : Slow s) :=
    ht hl _ ((M.drive.regular h₂).hermitian hs) (hp hl s hs)
  refine ⟨?_,he⟩
  intro s hs
  have hb := gap_positive hm.hx hm.hy hm.mass
  have hu := (abs_le.mp (he s hs)).1
  unfold spacing at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hh.1 hb.le]

end Plan

end Schedule
end Kitaev
