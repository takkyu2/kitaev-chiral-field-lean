module

public import Chiral.PlaneTone
public import Chiral.JetSymmetry
public import Chiral.PlaneSquare
public import Chiral.LongLift

/-!
# Nodal sums in an arbitrary oriented plane frame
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

open Scale

theorem box_sum_bound {F : Tile → Tile → ℂ} (hu : 0 ≤ u)
    (hf : ∀ o ∈ box r, ∀ q ∈ box r, ‖F o q‖ ≤ u) :
    ‖∑ o ∈ box r, ∑ q ∈ box r, F o q‖ ≤ 16*((r:ℝ)+1)^4*u := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _o ∈ box r, ∑ _q ∈ box r, u := Finset.sum_le_sum fun o ho =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hf o ho q hq)
    _ = ((box r).card:ℝ)^2*u := by simp only [Finset.sum_const,nsmul_eq_mul,pow_two,mul_assoc]
    _ ≤ (4*((r:ℝ)+1)^2)^2*u := by gcongr; apply box_card
    _ = _ := by ring

namespace Sample
variable (s : Sample x y)

def formAt (a b : ℝ) (r : ℕ) (X : Obs s.t.side) (e l f h : Bool) :=
  ∑ o ∈ box r, ∑ q ∈ box r, (tone a b e o*tone a b f q)*s.jet (o,l) (q,h) X

section
variable (a b : ℝ) (r : ℕ) (X Y : Obs s.t.side) (e l f h : Bool)

theorem form_add : s.formAt a b r (X+Y) e l f h =
    s.formAt a b r X e l f h + s.formAt a b r Y e l f h := by
  simp only [formAt,s.jet_add,mul_add,Finset.sum_add_distrib]

theorem form_sub : s.formAt a b r (X-Y) e l f h =
    s.formAt a b r X e l f h - s.formAt a b r Y e l f h := by
  simp only [formAt,s.jet_sub,mul_sub,Finset.sum_sub_distrib]

theorem form_smul (z : ℂ) : s.formAt a b r (z • X) e l f h =
    z * s.formAt a b r X e l f h := by
  simp only [formAt,s.jet_smul,Finset.mul_sum,mul_left_comm z]

theorem form_zero : s.formAt a b r 0 e l f h = 0 := by
  have hh := s.form_smul a b r (0:Obs s.t.side) e l f h (0:ℂ)
  simpa using hh

theorem form_sum {ι : Type} (T : Finset ι) (U : ι → Obs s.t.side) :
    s.formAt a b r (∑ i ∈ T, U i) e l f h = ∑ i ∈ T, s.formAt a b r (U i) e l f h := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [form_zero]
  | insert i T hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,form_add,ih]

theorem form_swap : s.formAt a b r X f h e l = -s.formAt a b r X e l f h := by
  rw [formAt,formAt,Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun q _ => ?_
  rw [jet_swap,mul_neg,mul_comm (tone _ _ f _)]

theorem form_star (hh : X.IsHermitian) :
    star (s.formAt a b r X e l f h) = -s.formAt a b r X (!e) l (!f) h := by
  simp only [formAt,star_sum,star_mul',tone_star,s.jet_star _ _ hh,mul_neg,Finset.sum_neg_distrib]

end

theorem form_bound (ha : Near a) (hb : Near b) (r : ℕ) (X : Obs s.t.side) (e l f h : Bool) :
    ‖s.formAt a b r X e l f h‖ ≤ 64*((r:ℝ)+1)^4*‖X‖ := by
  rw [show 64*((r:ℝ)+1)^4*‖X‖ = 16*((r:ℝ)+1)^4*(4*‖X‖) by ring]
  apply box_sum_bound (by positivity)
  intro o ho q hq
  rw [norm_mul,norm_mul,tone_unit ha hb,tone_unit ha hb,one_mul,one_mul]
  exact s.jet_le _ _ _

theorem form_neutral {X : Obs s.t.side} (hx : Kitaev.flat s.t.side*X*Kitaev.flat s.t.side = 0)
    (a b : ℝ) (r : ℕ) (e l f h : Bool) :
    s.formAt a b r X e l f h = 0 := by
  simp only [formAt,jet,s.feed_zero hx,map_zero,mean,mul_zero,trace_zero,Finset.sum_const_zero]


theorem form_support (hr : r ≤ n) (hn : n < s.t.side/2) {X : Obs s.t.side}
    (hX : Local (s.t.center,false) r X) (a b : ℝ) (e l f h : Bool) :
    s.formAt a b r X e l f h = s.formAt a b n X e l f h := by
  have he (o : Tile) (ho : o ∈ box n) (ho' : o ∉ box r) :
      r < rad s.t.center (s.t.point o) := by
    rw [s.t.radius (by omega : 2*n < s.t.side) ((mem_box _).mp ho)]
    exact lt_of_not_ge (fun hh => ho' ((mem_box _).mpr hh))
  rw [formAt,formAt]
  calc
    _ = ∑ o ∈ box r, ∑ q ∈ box n, (tone a b e o*tone a b f q)*s.jet (o,l) (q,h) X := by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_subset (box_le hr) fun q hq hq' => ?_
      rw [s.jet_swap (q,h),s.jet_out (hr.trans_lt hn) (q,h) _ hX (he _ hq hq'),neg_zero,mul_zero]
    _ = _ := by
      refine Finset.sum_subset (box_le hr) fun o ho ho' => Finset.sum_eq_zero fun q _ => ?_
      rw [s.jet_out (hr.trans_lt hn) (o,l) _ hX (he _ ho ho'),mul_zero]

theorem form_loss (ha : Near a) (hb : Near b) (r n : ℕ) (X : Obs s.t.side) (e l f h : Bool) :
    ‖s.formAt a b n X e l f h - s.formAt a b n (Soft.clip s.t.center r X) e l f h‖ ≤
      64*((n:ℝ)+1)^4*‖Propagation.loss (s.t.center,false) r X‖ := by
  rw [← form_sub]
  exact s.form_bound ha hb _ _ _ _ _ _

end Sample

end PlaneSpin
end Kitaev
