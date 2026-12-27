module

public import Chiral.JetStep
public import Chiral.JetResponse

/-!
# A summable uniform tail for nodal responses of rapidly localized operators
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

open Propagation Scale

def allowance (d : ℝ) (m r : ℕ) := 4096*d / ((r:ℝ)+1)^(m+1)

theorem allowance_goes (d : ℝ) (m : ℕ) :
    Tendsto (allowance d m) atTop (𝓝 0) := by
  unfold allowance
  have ht : Tendsto (fun r : ℕ => (r:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : m+1 ≠ 0)).comp ht)

namespace Sample
variable (s : Sample x y) {V : Obs s.t.side}

theorem form_change (ha : Near a) (hb : Near b) (hr : r ≤ n) (hn : n < s.t.side/2)
    (hV : Envelope s.t.center (m+6) V d 1) (e l f h : Bool) :
    ‖s.formAt a b n V e l f h-s.formAt a b r V e l f h‖*((r:ℝ)+1)^m ≤
      4096*d*(((r:ℝ)+1)⁻¹-((n:ℝ)+1)⁻¹) := by
  induction n,hr using Nat.le_induction with
  | base => simp
  | succ n hnr ih =>
    have hh := s.form_step ha hb hn hV e l f h
    have h₀ := ih (by omega)
    rw [Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right
      (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt a b n V e l f h) _) (by positivity)).trans
    rw [add_mul]
    have he : ((r:ℝ)+1)^m ≤ ((n:ℝ)+1)^m := by gcongr
    exact (add_le_add ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans hh)
      h₀).trans_eq (by ring)

theorem form_tail (ha : Near a) (hb : Near b) (hr : r ≤ n) (hn : n < s.t.side/2)
    (hV : Envelope s.t.center (m+6) V d 1) (e l f h : Bool) :
    ‖s.formAt a b n V e l f h-s.formAt a b r V e l f h‖ ≤ allowance d m r := by
  rw [allowance,le_div_iff₀ (by positivity),pow_succ,← mul_assoc]
  have ht := hV.nn
  apply (mul_le_mul_of_nonneg_right (s.form_change ha hb hr hn hV e l f h) (by positivity)).trans
  rw [mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [sub_mul,inv_mul_cancel₀ (by positivity : (r:ℝ)+1 ≠ 0)]
  exact sub_le_self _ (by positivity)

theorem form_cap (ha : Near a) (hb : Near b) (hn : n < s.t.side/2)
    (hV : Envelope s.t.center 6 V d 1) (e l f h : Bool) :
    ‖s.formAt a b n V e l f h‖ ≤ 4160*d := by
  have ht := s.form_tail ha hb (Nat.zero_le n) hn (m := 0) hV e l f h
  apply (norm_le_norm_sub_add _ (s.formAt a b 0 V e l f h)).trans
  apply (add_le_add ht (s.form_bound ha hb _ _ _ _ _ _)).trans
  norm_num [allowance]
  linarith [hV.norm]


def span := s.t.side/2-1

theorem span_lt : s.span < s.t.side/2 := by have := s.big; unfold span; omega

theorem span_ge (r : ℕ) : ∀ᶠ s in plane x y, r ≤ s.span := by
  filter_upwards [plane_large (2*r+2)] with t ht
  unfold span
  omega

theorem form_near (ha : Near a) (hb : Near b) (hr : r < s.t.side/2)
    (hV : Envelope s.t.center (m+6) V d 1) (e l f h : Bool) :
    ‖s.formAt a b r V e l f h-s.formAt a b s.span V e l f h‖ ≤ allowance d m r := by
  rw [norm_sub_rev]
  exact s.form_tail ha hb (by unfold span; omega) s.span_lt hV e l f h

end Sample

end PlaneSpin
end Kitaev
