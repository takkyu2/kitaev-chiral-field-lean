module

public import Chiral.MomentumEntry
public import Chiral.MomentumLimit

/-!
# Thermodynamic limit for each fixed pair, uniformly in all band states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}

theorem mode_cont (u : ℕ × ℕ) : Continuous (mode u) := by
  unfold mode
  fun_prop

set_option maxHeartbeats 600000 in
theorem regular_occupied (hx : Near x) (hy : Near y) (hk : κ ≠ 0) :
    RegularSymbol (occupied x y κ) := by
  intro a b
  have hc : Continuous (fun z : Momentum => ((z.1:ℂ),(z.2:ℂ))) := by fun_prop
  refine continuous_iff_continuousAt.mpr ?_
  intro z
  have hd := delta_pos hx hy hk (Circle.norm_coe z.1) (Circle.norm_coe z.2)
  let ι : Momentum → ℂ × ℂ := fun p => (p.1,p.2)
  let G : ℂ × ℂ → ℂ := fun p => occupied x y κ p.1 p.2 a b
  have hg : ContinuousAt G (ι z) := (occupied_smooth hd a b).continuousAt
  have hi : ContinuousAt ι z := hc.continuousAt
  change ContinuousAt (G ∘ ι) z
  exact hg.comp hi

theorem kernel_cont (h : RegularSymbol V) (u v : ℕ × ℕ) (a b : Fin 2) :
    Continuous (kernel V u v a b) :=
  ((mode_cont u).mul (h a b)).mul (mode_cont v).star

theorem symbol_limit (h : RegularSymbol V) (u v : ℕ × ℕ) (a b : Fin 2) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ t : Bool → ℂ, (∀ c, ‖t c‖ = 1) →
      ‖bundle (waveBasis L t) (samples L t V) (endpoint L u a) (endpoint L v b) -
        coefficient V u v a b‖ ≤ ε := by
  filter_upwards [avg_limit (kernel_cont h u v a b) he,eventually_gt_atTop u.1,
    eventually_gt_atTop u.2,eventually_gt_atTop v.1,eventually_gt_atTop v.2] with L hl hu hu' hv hv'
  intro inst t ht
  let s : Momentum := (⟨t false,mem_sphere_zero_iff_norm.mpr (ht false)⟩,
    ⟨t true,mem_sphere_zero_iff_norm.mpr (ht true)⟩)
  have hs : t = phase s := by funext c; cases c <;> rfl
  rw [hs,bundle_average s V ⟨hu,hu'⟩ ⟨hv,hv'⟩]
  exact hl s

theorem string_limit (h : RegularSymbol V) (u v : ℕ × ℕ) (a b : Fin 2) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (U : Obs L) F R, triplet U F V → InBand F R →
      ‖covariance U R (endpoint L u a) (endpoint L v b) - coefficient V u v a b‖ ≤ ε := by
  filter_upwards [symbol_limit h u v a b (show 0 < ε/3 by positivity)] with L hl
  intro inst U F R ht hr
  obtain ⟨w,t,hw,hn,hz,hc⟩ := ht.any_state hr
  let d := coefficient V u v a b
  have hd : ∑ r, w r * d = d := by rw [← Finset.sum_mul,hw,one_mul]
  rw [hc,← show ∑ r, w r * d = coefficient V u v a b from hd,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _r : Fin 3, ε/3)
  · apply Finset.sum_le_sum
    intro r _
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (hn r).2 (hl _ (hz r)) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  simp
  linarith

end Effective
end Kitaev
