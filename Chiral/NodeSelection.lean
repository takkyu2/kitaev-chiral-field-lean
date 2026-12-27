module

public import Chiral.NodeLimit

/-!
# Even and odd field selection in the full plane response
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

def Actual (A : Family) := ∀ᶠ t in large, (A t).IsHermitian
variable {M N : Table}

theorem Sound.swap (hA : Sound x y A M) (hx : Near x) (hy : Near y)
    (e l f h : Bool) : M f h e l = -M e l f h := by
  apply plane_unique hx hy (hA f h e l)
  exact (hA e l f h).neg.congr' <| Eventually.of_forall fun s => (s.form_swap _ _ _ _ _ _ _ _).symm

theorem Sound.herm (hA : Sound x y A M) (hx : Near x) (hy : Near y) (hh : Actual A)
    (e l f h : Bool) : star (M e l f h) = -M (!e) l (!f) h := by
  apply plane_unique hx hy (hA e l f h).star
  apply (hA (!e) l (!f) h).neg.congr'
  filter_upwards [inherit_size hh] with s hs
  exact (s.form_star _ _ _ _ _ _ _ _ hs).symm

theorem Echo.forbid (hA : Echo A (z • A)) (hx : Near x) (hy : Near y) (hh : Actual A)
    (he : z*parity i j = 1) :
    Tendsto (fun s => s.jet i j (A s.t)) (plane x y) (𝓝 0) := by
  obtain ⟨w,hw,hz⟩ := hA.jet hx hy i j
  rw [he,one_mul] at hz
  have ht : star w = -w := by
    apply plane_unique hx hy hw.star
    apply hw.neg.congr'
    filter_upwards [inherit_size hh] with s hs
    exact (s.jet_star _ _ hs).symm
  rw [hz] at ht
  rwa [neg_eq_self.mp ht.symm] at hw

theorem Echo.box_zero (hA : Echo A (z • A)) (hx : Near x) (hy : Near y) (hh : Actual A)
    (he : z*(colorSign l*colorSign h) = 1) (e f : Bool) (r : ℕ) :
    Tendsto (fun s => s.formAt x y r (A s.t) e l f h) (plane x y) (𝓝 0) := by
  have hs (o q : Tile) := (hA.forbid hx hy hh (i := (o,l)) (j := (q,h)) he).const_mul
    (tone x y e o*tone x y f q)
  have ht := tendsto_finsetSum (box r) (fun o _ => tendsto_finsetSum (box r) (fun q _ => hs o q))
  simpa only [mul_zero,Finset.sum_const_zero,Sample.formAt] using ht

theorem Sound.selection (hA : Sound x y A M) (hx : Near x) (hy : Near y)
    (hc : Echo A (z • A)) (hh : Actual A) (hV : Localized A (m+6) d)
    (he : z*(colorSign l*colorSign h) = 1) (e f : Bool) : M e l f h = 0 := by
  have := plane_neBot hx hy
  have hu (r : ℕ) : ‖M e l f h-0‖ ≤ allowance d m r := by
    apply le_of_tendsto ((hA e l f h).sub (hc.box_zero hx hy hh he e f r)).norm
    filter_upwards [inherit_size hV,Sample.span_ge r] with s hs ht
    exact s.form_tail hx hy ht s.span_lt hs e l f h
  have hv := ge_of_tendsto (allowance_goes d m) (Eventually.of_forall hu)
  simpa using hv

end PlaneSpin
end Kitaev
