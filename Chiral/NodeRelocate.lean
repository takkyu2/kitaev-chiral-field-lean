module

public import Chiral.NodeShift

/-!
# Translation of a compactly supported nodal response in an arbitrary flat sector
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

namespace Sample
variable (s : Sample x y) (o : Tile) {X : Obs s.t.side}

theorem slide_jet (h : size o+r < s.t.side/2)
    (hX : Local (s.t.point o,false) r X) (a b : Tile) (l h' : Bool) :
    s.jet (o+a,l) (o+b,h') X = (s.slide o).jet (a,l) (b,h') X := by
  have he := input_move s.big
    ((Nat.add_le_add_right (s.t.distance o) r).trans_lt h) hX s.k
  rw [jet_raw,jet_raw,s.t.slide_align,s.t.slide_align,mul_mul_mul_comm,thread_sq s.even s.flat,
    one_mul]
  simp only [testJet,he,slide,View.pin,s.t.slide_site]

theorem slide_zero (hn : n + size o < s.t.side/2) (hr : r ≤ n)
    (hX : Local (s.t.point o,false) r X) (hq : q ∈ box n) (hs : r < size (q-o))
    (l : Bool) (i : Strip) : s.jet (q,l) i X = 0 := by
  have hh : size (q-o) ≤ n+size o := by
    rw [sub_eq_add_neg]
    exact (size_add _ _).trans (Nat.add_le_add ((mem_box _).mp hq) (by simp [size]))
  have hd : r < rad (s.t.point o) (s.t.point q) := by
    have hc := (s.t.slide o).radius (by omega : 2*(n+size o) < s.t.side) hh
    rw [s.t.slide_point,show o+(q-o)=q by abel] at hc
    exact hs.trans_eq hc.symm
  have he : s.t.pin (q,l) ∉ pins (s.t.point o) r := by
    rw [mem_pins]
    have hh : Patch.cell (s.t.pin (q,l)) = s.t.point q := by
      unfold View.pin Wick.point; split <;> rfl
    rw [hh]; exact hd.not_ge
  have hh := Soft.grad_zero.mpr ((Soft.input_test s.big (by omega) hX s.k).small _ he)
  have hf := input_move s.big (show rad s.t.center (s.t.point o)+r < s.t.side/2 by
    have := s.t.distance o; omega) hX s.k
  rw [jet_raw,testJet,hf,hh,map_zero,mean,mul_zero,trace_zero,mul_zero]

theorem slide_form (hx : Near x) (hy : Near y) (hn : n+size o < s.t.side/2)
    (hr : size o+r ≤ n) (hX : Local (s.t.point o,false) r X)
    (e l f h : Bool) :
    s.formAt x y n X e l f h =
      (tone x y e o*tone x y f o)*(s.slide o).formAt x y r X e l f h := by
  unfold formAt
  rw [slide_box o hr,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [slide_box o hr,Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [s.slide_jet o (by omega) hX,tone_add hx hy,tone_add hx hy]
      ring
    intro v hv hv'
    rw [s.jet_swap (v,h),s.slide_zero o hn (by omega) hX hv hv',neg_zero,mul_zero]
  intro u hu hu'
  exact Finset.sum_eq_zero fun v _ => by rw [s.slide_zero o hn (by omega) hX hu hu',mul_zero]

theorem slide_all (hx : Near x) (hy : Near y) (hr : r+2*size o < s.t.side/2)
    (hX : Local (s.t.point o,false) r X) (e l f h : Bool) :
    s.formAt x y s.span X e l f h =
      (tone x y e o*tone x y f o)*(s.slide o).formAt x y s.span X e l f h := by
  have ht : Local (s.t.center,false) (size o+r) X :=
    hX.move (Nat.add_le_add_right (s.t.distance o) _)
  have he : size o+r ≤ s.span := by unfold span; omega
  have hs : Local ((s.slide o).t.center,false) r X := hX
  rw [← s.form_support he s.span_lt ht,← (s.slide o).form_support
    (show r ≤ s.span by omega) s.span_lt hs]
  exact s.slide_form o hx hy (by omega) le_rfl hX _ _ _ _

end Sample

end PlaneSpin
end Kitaev
