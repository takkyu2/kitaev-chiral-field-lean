module

public import Chiral.JetForm

/-!
# Decay of the change on adding a single layer of sites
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

namespace Sample
variable (s : Sample x y) {V : Obs s.t.side}

theorem form_one_more (ha : Near a) (hb : Near b) (hr : r+1 < s.t.side/2)
    (e l f h : Bool) (V : Obs s.t.side) :
    ‖s.formAt a b (r+1) V e l f h-s.formAt a b r V e l f h‖ ≤
      2048*((r:ℝ)+1)^4*‖loss (s.t.center,false) r V‖ := by
  have ht := s.form_support (Nat.le_succ r) hr (cut_spec (s.t.center,false) r V).1 a b e l f h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.formAt a b (r+1) (Soft.clip s.t.center r V) e l f h) _).trans
  apply (add_le_add (s.form_loss ha hb _ _ _ _ _ _ _) (show
    ‖s.formAt a b (r+1) (Soft.clip s.t.center r V) e l f h - s.formAt a b r V e l f h‖ ≤
      64*((r:ℝ)+1)^4*‖loss (s.t.center,false) r V‖ by
        rw [norm_sub_rev,Soft.clip,← ht]
        exact s.form_loss ha hb _ _ _ _ _ _ _)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Nat.cast_succ]
  have hv := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)+1+1)
    (by linarith : (r:ℝ)+1+1 ≤ 2*((r:ℝ)+1)) 4
  rw [mul_pow] at hv
  nlinarith only [hv,show 0 ≤ ((r:ℝ)+1)^4 by positivity]

theorem form_step (ha : Near a) (hb : Near b) (hr : r+1 < s.t.side/2)
    (hV : Envelope s.t.center (m+6) V d 1) (e l f h : Bool) :
    ‖s.formAt a b (r+1) V e l f h-s.formAt a b r V e l f h‖*((r:ℝ)+1)^m ≤
      4096*d*(((r:ℝ)+1)⁻¹-((r:ℝ)+1+1)⁻¹) := by
  have hd := hV.nn
  have ht := hV.tail r
  rw [one_pow,mul_one,pow_add] at ht
  let z := ‖loss (s.t.center,false) r V‖
  have hz : 0 ≤ z := norm_nonneg _
  apply (mul_le_mul_of_nonneg_right (s.form_one_more ha hb hr e l f h V) (by positivity)).trans
  generalize hu : (r:ℝ)+1 = u at *
  have hv : 1 ≤ u := by rw [← hu]; simp
  have hp : 0 < u := by linarith
  change 2048*u^4*z*u^m ≤ _
  change z*(u^m*u^6) ≤ d at ht
  field_simp
  have hw := mul_le_mul_of_nonneg_left (show u+1 ≤ 2*u by linarith)
    (by positivity : 0 ≤ z*u^m*u^5)
  nlinarith only [hw,ht]

end Sample

end PlaneSpin
end Kitaev
