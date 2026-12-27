module

public import Chiral.MotionSum

/-!
# Two simultaneous samples in a common flux sector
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

set_option maxHeartbeats 600000 in
theorem finite_motion (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ 1)
    (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (hq : Slice g a b κ Q) (ho : Q ≠ 0)
    (hh : CellCost (6*stepSize x y a b) L)
    (hr : r < L/2) (hX : Envelope p 10 X d 1)
    (hY : Envelope p 6 (X-Y) (c*stepSize x y a b) 1) (e l f h : Bool) :
    ‖(sampleOf hL hl hm hp hn p false).formAt x y r X e l f h -
      (sampleOf hL hl hm hq ho p false).formAt a b r Y e l f h‖ ≤
      (10^23*d+4160*c)*stepSize x y a b + 2*allowance d 4 r := by
  let s := sampleOf hL hl hm hp hn p false
  let t := sampleOf hL hl hm hq ho p false
  let Z := Soft.clip p r X
  have hu := clip_change hL hl hx hy hk hm hp hn ha hb hq ho hh hr hX e l f h
  have hv : ‖s.formAt x y r X e l f h-s.formAt x y r Z e l f h‖ ≤ allowance d 4 r := by
    rw [norm_sub_rev]
    exact s.clip_cost hx hy (m := 4) hX r e l f h
  have hw : ‖t.formAt a b r Z e l f h-t.formAt a b r X e l f h‖ ≤ allowance d 4 r :=
    t.clip_cost ha hb (m := 4) hX r e l f h
  have he : ‖t.formAt a b r X e l f h-t.formAt a b r Y e l f h‖ ≤ 4160*(c*stepSize x y a b) := by
    erw [← t.form_sub a b r X Y e l f h]; exact t.form_cap ha hb hr hY e l f h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt x y r Z e l f h) _).trans
  apply (add_le_add hv ((norm_sub_le_norm_sub_add_norm_sub _ (t.formAt a b r Z e l f h) _).trans
    (add_le_add hu ((norm_sub_le_norm_sub_add_norm_sub _ (t.formAt a b r X e l f h) _).trans
      (add_le_add hw he))))).trans_eq
  ring

theorem paired_choice (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b)
    (hδ : 0 < stepSize x y a b) {F : Sample x y → Prop} {G : Sample a b → Prop}
    (hf : ∀ᶠ s in plane x y, F s) (hg : ∀ᶠ s in plane a b, G s) :
    ∃ (L : ℕ) (_ : NeZero L) (hL : 2 ≤ L) (hl : Even L) (k : Gauge L) (P Q : Obs L)
      (κ : ℝ) (_ : κ ≠ 0) (hm : |κ| ≤ 1) (hp : Slice k x y κ P) (hn : P ≠ 0)
      (hq : Slice k a b κ Q) (ho : Q ≠ 0),
      CellCost (6*stepSize x y a b) L ∧
      F (sampleOf hL hl hm hp hn 0 false) ∧ G (sampleOf hL hl hm hq ho 0 false) := by
  obtain ⟨n,u,hu,hf⟩ := plane_iff.mp hf
  obtain ⟨m,v,hv,hg⟩ := plane_iff.mp hg
  obtain ⟨r,hr⟩ := eventually_atTop.mp (mesh (show 0 < 6*stepSize x y a b by positivity))
  let L := 2*(n+m+r+2^246)
  have hL : 2^246 ≤ L := by unfold L; omega
  have hl : Even L := even_two_mul _
  have hn : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  let κ := min (Patch.maxMass 80) (min (u/2) (v/2))
  have hκ : 0 < κ := lt_min (Patch.maxMass_pos _) (lt_min (by positivity) (by positivity))
  have hb' : |κ| ≤ Patch.maxMass 80 := by rw [abs_of_pos hκ]; exact min_le_left _ _
  obtain ⟨k,P,hp,hnp⟩ := Soft.slice_choice hL hl hx hy hκ.ne' hb'
  obtain ⟨Q,hq,hnq⟩ := new_slice hL hl ha hb hκ.ne' hb' hp hnp
  refine ⟨L,inferInstance,hn,hl,k,P,Q,κ,hκ.ne',hb'.trans (Patch.maxMass_le _),hp,hnp,hq,hnq,
    hr L (by unfold L; omega),hf _ (show n ≤ L by unfold L; omega) ?_,
    hg _ (show m ≤ L by unfold L; omega) ?_⟩
  · change |κ| < u
    rw [abs_of_pos hκ]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  change |κ| < v
  rw [abs_of_pos hκ]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)

end PlaneSpin
end Kitaev
