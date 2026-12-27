module

public import Chiral.NodeAverage

/-!
# Changing vacua in a finite nodal sum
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

theorem view_iff {p : View → Prop} : (∀ᶠ t in large, p t) ↔
    ∃ n : ℕ, ∀ t, n ≤ t.side → p t := by
  rw [large,eventually_comap,eventually_atTop]
  exact ⟨fun ⟨n,h⟩ => ⟨n, fun t ht => h _ ht t rfl⟩,fun ⟨n,h⟩ => ⟨n,fun l hl t he => h t (he.symm ▸ hl)⟩⟩

theorem form_shift (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hm : |κ| ≤ 1)
    (hp : Slice g x y κ P) (hn : P ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0) (hu : |τ| ≤ 1)
    (hq : Slice g a b τ Q) (ho : Q ≠ 0)
    (hd : 0 ≤ d) (hs : shiftSize x y κ a b τ ≤ d) (hh : CellCost (6*d) L)
    (hr : r < L/2) (hX : Local (p,false) r X) (c e l f h : Bool) :
    ‖(sampleOf hL hl hm hp hn p c).formAt a b r X e l f h -
      (sampleOf hL hl hu hq ho p c).formAt a b r X e l f h‖ ≤
      16*10^18 * ((r:ℝ)+1)^8*d*‖X‖ := by
  let s := sampleOf hL hl hm hp hn p c
  let t := sampleOf hL hl hu hq ho p c
  change ‖s.formAt a b r X e l f h - t.formAt a b r X e l f h‖ ≤ _
  rw [norm_sub_rev]
  unfold Sample.formAt
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [show 16*10^18 * ((r:ℝ)+1)^8*d*‖X‖ =
    16*((r:ℝ)+1)^4*(10^18 * ((r:ℝ)+1)^4*d*‖X‖) by ring]
  apply box_sum_bound (by positivity)
  intro o _ q _
  rw [← mul_sub,norm_mul,norm_mul,tone_unit ha hb,tone_unit ha hb,one_mul,one_mul]
  erw [t.jet_raw,s.jet_raw]
  have he (Y : Obs L) (i j : Strip) : t.t.align t.k i * t.t.align t.k j *
      mean (plus t.R) (testJet t.k t.t.center (t.t.pin i) (t.t.pin j) Y) =
      s.t.align s.k i * s.t.align s.k j *
      mean (plus Q) (testJet g p (s.t.pin i) (s.t.pin j) Y) := rfl
  erw [he,← mul_sub,norm_mul,norm_mul,s.norm_align,s.norm_align,one_mul,one_mul]
  exact jet_shift hL hl hx hy hk hp hn ha hb ht hq ho hd hs hh hr hX _ _

theorem Sample.clip_cost (s : Sample x y) (hx : Near x) (hy : Near y)
    {X : Obs s.t.side} (hv : Envelope s.t.center (m+6) X d 1) (r : ℕ) (e l f h : Bool) :
    ‖s.formAt x y r (Soft.clip s.t.center r X) e l f h - s.formAt x y r X e l f h‖ ≤
      allowance d m r := by
  rw [norm_sub_rev]
  apply (s.form_loss hx hy _ _ _ _ _ _ _).trans
  have hh := hv.tail r
  rw [one_pow,mul_one] at hh
  rw [allowance,le_div_iff₀ (by positivity)]
  apply le_trans (b := 64*(‖loss (s.t.center,false) r X‖ * ((r:ℝ)+1)^(m+5)))
  · exact le_of_eq (by rw [pow_add,pow_succ]; ring)
  have : 0 ≤ d := hv.nn
  have ht : ((r:ℝ)+1)^(m+5) ≤ ((r:ℝ)+1)^(m+6) :=
    pow_le_pow_right₀ (by simp) (by omega)
  linarith only [this,hh,mul_le_mul_of_nonneg_left ht (norm_nonneg (loss (s.t.center,false) r X))]

end PlaneSpin
end Kitaev
