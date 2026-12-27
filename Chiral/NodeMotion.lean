module

public import Chiral.NodeRelocate
public import Chiral.NodeFlip

/-!
# Plane response under translation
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

open Propagation Scale

theorem slide_bound {z : ℝ} (hn : n ≤ 2*r+1)
    (hz : 0 ≤ z) (hb : z*((r:ℝ)+1)^6 ≤ d) :
    64*((n:ℝ)+1)^4*z+64*((n:ℝ)+1)^4*z ≤ allowance d 0 r := by
  have ht : (n:ℝ)+1 ≤ 2*((r:ℝ)+1) := by
    have : (n:ℝ) ≤ 2*r+1 := by exact_mod_cast hn
    linarith
  rw [allowance,le_div_iff₀ (by positivity),pow_one]
  apply le_trans (b := (64*(2*((r:ℝ)+1))^4*z+64*(2*((r:ℝ)+1))^4*z)*((r:ℝ)+1))
  · gcongr
  have hv := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp : 1 ≤ (r:ℝ)+1) (by decide : 5 ≤ 6)) hz
  nlinarith only [hv,hb,show 0 ≤ z*((r:ℝ)+1)^5 by positivity]

theorem Sample.slide_cost (s : Sample x y) (hx : Near x) (hy : Near y)
    (ho : 4*size o ≤ s.span) {X : Obs s.t.side}
    (hV : Envelope (s.t.point o) 6 X d 1) (e l f h : Bool) :
    ‖s.formAt x y s.span X e l f h -
      (tone x y e o*tone x y f o)*(s.slide o).formAt x y s.span X e l f h‖ ≤
      allowance d 0 (s.span/2) := by
  let r := s.span/2
  let Y := Soft.clip (s.t.point o) r X
  have hc : Local (s.t.point o,false) r Y := (cut_spec _ _ _).1
  have ht : r + 2*size o < s.t.side/2 := by have := s.span_lt; unfold r; omega
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt x y s.span Y e l f h) _).trans
  have hz := hV.tail r
  rw [one_pow,mul_one] at hz
  apply le_trans _ (slide_bound (n := s.span) (by unfold r; omega) (norm_nonneg _) hz)
  apply add_le_add
  · rw [← form_sub]; exact s.form_bound hx hy _ _ _ _ _ _
  rw [s.slide_all o hx hy ht hc,← mul_sub,norm_mul,norm_mul,tone_unit hx hy,tone_unit hx hy,
    one_mul,one_mul,norm_sub_rev]
  exact (s.slide o).form_loss hx hy _ _ _ _ _ _ _

theorem Sound.relocate (hA : Sound x y A M) (hx : Near x) (hy : Near y)
    (hV : Localized A 6 d) (o : Tile) :
    Sound x y (PlaneSpin.relocate o A) (fun e l f h => (tone x y e o*tone x y f o)*M e l f h) := by
  intro e l f h
  have hh := ((hA e l f h).comp (slide_tendsto x y o)).const_mul
    (tone x y e o*tone x y f o)
  have ht : Tendsto (fun s : Sample x y => s.span/2) (plane x y) atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [Sample.span_ge (2*b)] with s hs using by omega
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := half_pos he
  filter_upwards [Metric.tendsto_nhds.mp hh _ hp,((allowance_goes d 0).comp ht).eventually
    (gt_mem_nhds hp), (slide_tendsto x y o).eventually (inherit_size hV),
      Sample.span_ge (4*size o)] with s hs hu hv hw
  apply (dist_triangle _ ((tone x y e o*tone x y f o)*(s.slide o).sound A e l f h) _).trans_lt
  apply (add_lt_add _ hs).trans_eq (add_halves ε)
  rw [dist_eq_norm]
  exact (s.slide_cost hx hy hw hv e l f h).trans_lt hu

end PlaneSpin
end Kitaev
