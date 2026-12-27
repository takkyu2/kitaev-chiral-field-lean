module

public import Chiral.MotionForm

/-!
# Lipschitz continuity of plane responses under joint changes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

open Scale Propagation
variable {δ c v u' : ℝ}

theorem span_tends (x y : ℝ) : Tendsto Sample.span (plane x y) atTop :=
  tendsto_atTop.2 Sample.span_ge

set_option maxHeartbeats 500000 in
theorem Sound.move (hA : Sound x y A M) (hB : Sound a b B N)
    (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b) (hδ : 0 < stepSize x y a b)
    (hX : Localized A 10 d) (hY : Localized (A-B) 6 (c*stepSize x y a b)) (e l f h : Bool) :
    ‖M e l f h-N e l f h‖ ≤ (10^23*d+4160*c)*stepSize x y a b := by
  let u := (10^23*d+4160*c)*stepSize x y a b
  by_contra! hh
  let ε := (‖M e l f h-N e l f h‖-u)/5
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by norm_num)
  have hf : ∀ᶠ s in plane x y, dist (s.sound A e l f h) (M e l f h) < ε ∧
      allowance d 4 s.span < ε ∧ Envelope s.t.center 10 (A s.t) d 1 ∧
      Envelope s.t.center 6 (A s.t - B s.t) (c*stepSize x y a b) 1 := by
    exact (Metric.tendsto_nhds.mp (hA e l f h) ε he).and
      ((((allowance_goes d 4).comp (span_tends x y)).eventually (gt_mem_nhds he)).and
        ((inherit_size hX).and (inherit_size hY)))
  obtain ⟨L,inst,hL,hl,g,P,Q,κ,hk,hm,hp,hn,hq,ho,hg,⟨h₁,h₂,h₃,h₄⟩,h₅⟩ :=
    paired_choice hx hy ha hb hδ hf (Metric.tendsto_nhds.mp (hB e l f h) ε he)
  let s := sampleOf hL hl hm hp hn 0 false
  let t := sampleOf hL hl hm hq ho 0 false
  have hi : ‖s.sound A e l f h-t.sound B e l f h‖ ≤ u+2*allowance d 4 s.span :=
    finite_motion hL hl hx hy hk hm hp hn ha hb hq ho hg
      (show s.span < L/2 from s.span_lt) (p := 0) (X := A s.t) (Y := B s.t) h₃ h₄ e l f h
  have hw := norm_sub_le_norm_sub_add_norm_sub (M e l f h) (s.sound A e l f h) (N e l f h)
  have hv := norm_sub_le_norm_sub_add_norm_sub (s.sound A e l f h) (t.sound B e l f h) (N e l f h)
  rw [norm_sub_rev (M e l f h) (s.sound A e l f h)] at hw
  rw [dist_eq_norm] at h₁ h₅
  change ‖s.sound A e l f h-M e l f h‖ < ε at h₁
  change allowance d 4 s.span < ε at h₂
  change ‖t.sound B e l f h-N e l f h‖ < ε at h₅
  dsimp only [ε] at he h₁ h₂ h₅
  linarith only [he,h₁,h₂,h₅,hi,hw,hv]

end PlaneSpin
end Kitaev
