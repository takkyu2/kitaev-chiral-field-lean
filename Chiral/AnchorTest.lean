module

public import Chiral.AnchorModel
public import Chiral.FlatTest

/-!
# Finite clipped nodal price, uniformly in every slow spatial profile
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

variable {a₀ b₀ δ ε : ℝ}

def testFee (r m : ℕ) (d u δ ε : ℝ) :=
  16*10^18*((r:ℝ)+1)^8*δ*(compareFee (m+6)*u^2) +
  allowance ((d+3*compareFee (m+6))*u^2) m r + 3*ε

theorem test_bound (hx : Near x) (hy : Near y) (hu : Weak J h u) (hv : u ≤ 1)
    (hδ : 0 < δ) (he : 0 < ε) (d : ℝ) (r m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L →
    ∀ (g : Gauge L) (P : Obs L) (a₀ b₀ κ : ℝ), Near a₀ → Near b₀ → κ ≠ 0 →
    |κ| ≤ 1 → Slice g a₀ b₀ κ P → P ≠ 0 → |a₀-x|+|b₀-y|+|κ| < δ →
    ∀ (s : Cell L → ℝ), Thermal.Slow s → ∀ G : Cell L → Obs L,
      (∀ p, Envelope p (m+6) (G p) (d*u^2) 1) →
      (∀ p, flat L * G p * flat L = flat L * cellBlur x y (adjusted x y J h s) p * flat L) →
      Pass g x y P r G (testFee r m d u δ ε) := by
  have h₂ := (silent₂ hx hy hu).cancel hx hy (compare₂ hx hy hu (m+6)).localize hδ he r
  have h₃ := (silent₃ hx hy hu).cancel hx hy (compare₃ hx hy hu hv (m+6)).localize hδ he r
  have hr : ∀ᶠ L : ℕ in atTop, 64*((r:ℝ)+1)^4*compareError ≤ L*ε := by
    have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (64*((r:ℝ)+1)^4*compareError/ε))]
      with L hL
    exact (div_le_iff₀ he).mp hL
  filter_upwards [h₂,h₃,hr,eventually_ge_atTop (2*r+17)] with L ht hw hh hL
  intro inst hl g P a₀ b₀ κ ha hb hk hm hp hn hs s hslow G hG hflat
  have hf := (pass_amp (ht hl g P a₀ b₀ κ ha hb hk hm hp hn hs) hslow 2).add
    (pass_amp (hw hl g P a₀ b₀ κ ha hb hk hm hp hn hs) hslow 3)
  have hq (p) := (compare_error hx hy (weak_one hu hv) hslow hl (by omega) p).change
    (hflat p) (T := comparison x y J h s p) rfl
  have hg (p) := (hG p).sub (comparison_env hx hy hu hv hslow (by omega) p (m+6))
  apply (Pass.replace hx hy hl (by omega) (by omega) hm hp hn hf hg hq hh).mono
  apply le_of_eq
  unfold testPrice testFee allowance compareFee
  ring

end PlaneSpin
end Kitaev
