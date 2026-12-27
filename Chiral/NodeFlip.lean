module

public import Chiral.NodeSelection

/-!
# Inversion exchanges sublattices with the oriented Majorana sign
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

abbrev View.rev (t : View) : View := ⟨t.side,t.center,!t.flip⟩
def reflect (A : Family) : Family := fun t => A t.rev

abbrev Sample.rev (s : Sample x y) : Sample x y :=
  ⟨s.t.rev,s.even,s.big,s.k,s.flat,s.m,s.small,s.R,s.state,s.support,s.zero⟩

theorem rev_tendsto (x y : ℝ) : Tendsto Sample.rev (plane x y) (plane x y) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨n,δ,hδ,h⟩ := plane_iff.mp hU
  exact plane_iff.mpr ⟨n,δ,hδ,fun s hs hu => h s.rev hs hu⟩

theorem View.rev_site (t : View) (q : Tile) (l : Bool) :
    t.rev.site (q,l) = t.site (-q,!l) := by
  cases hh : t.flip <;> simp [site,rev,point_eq,signed,hh]

theorem View.rev_align (t : View) (k : Gauge t.side) (q : Tile) (l : Bool) :
    t.rev.align k (q,l) = colorSign t.flip * colorSign l * t.align k (-q,!l) := by
  cases hh : t.flip <;> cases l <;> simp [align,rev,signed,sign,hh,colorSign]

theorem color_sq (b : Bool) : colorSign b * colorSign b = 1 := by
  cases b <;> simp [colorSign]

theorem Sample.rev_jet (s : Sample x y) (o q : Tile) (l h : Bool) (X : Obs s.t.side) :
    s.rev.jet (o,l) (q,h) X = (colorSign l*colorSign h)*s.jet (-o,!l) (-q,!h) X := by
  rw [s.rev.jet_raw,s.jet_raw]
  simp only [rev,View.pin,s.t.rev_align,s.t.rev_site]
  rw [show colorSign s.t.flip * colorSign l * s.t.align s.k (-o,!l) *
      (colorSign s.t.flip * colorSign h * s.t.align s.k (-q,!h)) =
      (colorSign l*colorSign h)*(s.t.align s.k (-o,!l)*s.t.align s.k (-q,!h)) by
        linear_combination colorSign l * colorSign h * s.t.align s.k (-o,!l) *
          s.t.align s.k (-q,!h) * color_sq s.t.flip,mul_assoc]

theorem box_neg (r : ℕ) (F : Tile → ℂ) :
    (∑ o ∈ box r, F o) = ∑ o ∈ box r, F (-o) := by
  symm
  refine Finset.sum_bij (fun o _ => -o) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro o ho; simpa [mem_box,size] using ho
  · exact fun _ _ _ _ hu => neg_injective hu
  exact fun o ho => ⟨-o,by simpa [mem_box,size] using ho,neg_neg _⟩

theorem Sample.rev_form (s : Sample x y) (hx : Near x) (hy : Near y)
    (r : ℕ) (X : Obs s.t.side) (e l f h : Bool) :
    s.rev.formAt x y r X e l f h =
      (colorSign l*colorSign h)*s.formAt x y r X (!e) (!l) (!f) (!h) := by
  rw [formAt,formAt,box_neg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [box_neg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [s.rev_jet,tone_neg hx hy,tone_neg hx hy,neg_neg,neg_neg]
  ring

theorem Sound.reversal (hA : Sound x y A M) (hx : Near x) (hy : Near y) :
    Sound x y (reflect A) (fun e l f h => (colorSign l*colorSign h)*M (!e) (!l) (!f) (!h)) := by
  intro e l f h
  apply (((hA (!e) (!l) (!f) (!h)).comp (rev_tendsto x y)).const_mul
    (colorSign l*colorSign h)).congr'
  filter_upwards with s
  exact (s.rev.rev_form hx hy s.span (A s.t.rev) e l f h).symm.trans (by
    cases s with
    | mk t => cases t with
      | mk L p b => cases b <;> rfl)

end PlaneSpin
end Kitaev
