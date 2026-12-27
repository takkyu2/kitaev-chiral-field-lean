module

public import Chiral.NodeConv
public import Chiral.JetTail

/-!
# Plane response at all four nodal waves and its uniform volume control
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

open Scale Propagation

abbrev Table := Bool → Bool → Bool → Bool → ℂ

def Sample.sound (s : Sample x y) (A : Family) : Table :=
  s.formAt x y s.span (A s.t)

def node (x y : ℝ) (A : Family) : Table := fun e l f h =>
  limUnder (plane x y) (fun s => s.sound A e l f h)

def Localized (A : Family) (n : ℕ) (d : ℝ) :=
  ∀ᶠ t in large, Envelope t.center n (A t) d 1

def Sound (x y : ℝ) (A : Family) (M : Table) :=
  ∀ e l f h, Tendsto (fun s : Sample x y => s.sound A e l f h) (plane x y) (𝓝 (M e l f h))

variable {M N : Table}

theorem Standard.sound (hA : Standard x y A) (hx : Near x) (hy : Near y)
    (hV : Localized A (m+6) d) : Sound x y A (node x y A) := by
  have := plane_neBot hx hy
  intro e l f h
  apply Conv.tends
  apply Conv.approx
  intro ε he
  obtain ⟨r,hr⟩ := ((allowance_goes d m).eventually (gt_mem_nhds he)).exists
  refine ⟨_,hA.finite x y r e l f h,?_⟩
  filter_upwards [inherit_size hV,Sample.span_ge r] with s hs ht
  exact (s.form_tail hx hy ht s.span_lt hs e l f h).trans (le_of_lt hr)

theorem Sound.unique (ha : Sound x y A M) (hb : Sound x y A N)
    (hx : Near x) (hy : Near y) : M = N :=
  funext fun e => funext fun l => funext fun f => funext fun h =>
    plane_unique hx hy (ha e l f h) (hb e l f h)

theorem Sound.bound (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hV : Localized A 6 d) (e l f h : Bool) : ‖M e l f h‖ ≤ 4160*d := by
  have := plane_neBot hx hy
  apply le_of_tendsto (ha e l f h).norm
  filter_upwards [inherit_size hV] with s hs
  exact s.form_cap hx hy s.span_lt hs _ _ _ _

theorem Sound.add (ha : Sound x y A M) (hb : Sound x y B N) :
    Sound x y (A+B) (M+N) := by
  intro e l f h
  simp only [Sample.sound,Pi.add_apply,Sample.form_add]
  exact (ha e l f h).add (hb e l f h)

theorem Sound.sub (ha : Sound x y A M) (hb : Sound x y B N) :
    Sound x y (A-B) (M-N) := by
  intro e l f h
  simp only [Sample.sound,Pi.sub_apply,Sample.form_sub]
  exact (ha e l f h).sub (hb e l f h)

theorem Sound.smul (ha : Sound x y A M) (z : ℂ) : Sound x y (z • A) (z • M) := by
  intro e l f h
  simp only [Sample.sound,Pi.smul_apply,Sample.form_smul,smul_eq_mul]
  exact (ha e l f h).const_mul z

theorem sound_zero (x y : ℝ) : Sound x y 0 0 := by
  intro e l f h
  simp only [Sample.sound,Pi.zero_apply,Sample.form_zero]
  exact tendsto_const_nhds

theorem sound_sum {ι : Type} {S : Finset ι} {A : ι → Family} {M : ι → Table}
    (h : ∀ i ∈ S, Sound x y (A i) (M i)) : Sound x y (∑ i ∈ S, A i) (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact sound_zero _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem Sound.close (ha : Sound x y A M) (hx : Near x) (hy : Near y)
    (hV : Localized A (m+6) d) (he : 0 < ε) (r : ℕ) :
    ∀ᶠ s in plane x y, ∀ e l f h,
      ‖s.formAt x y r (A s.t) e l f h-M e l f h‖ ≤ allowance d m r + ε := by
  simp only [eventually_all]
  intro e l f h
  filter_upwards [Metric.tendsto_nhds.mp (ha e l f h) ε he,inherit_size hV,Sample.span_ge r]
    with s hs ht hu
  rw [dist_eq_norm] at hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ (s.sound A e l f h) _).trans
    (add_le_add (s.form_near hx hy (hu.trans_lt s.span_lt) ht e l f h) hs.le)

end PlaneSpin
end Kitaev
