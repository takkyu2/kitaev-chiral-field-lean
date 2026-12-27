module

public import Chiral.NodePair

/-!
# Two endpoints give an exact determinant of the external waves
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

theorem Sample.form_pair (s : Sample x y) (hi : size i.1 ≤ s.span) (hj : size j.1 ≤ s.span)
    {X : Obs s.t.side} (he : s.feed X = z • (s.legAt i*s.legAt j*s.base))
    (e l f h : Bool) : s.formAt x y s.span X e l f h = pairWave x y z i j e l f h := by
  rw [Sample.formAt,pairWave]
  calc
    _ = z*((∑ o ∈ box s.span, tone x y e o*hit (o,l) i) *
        (∑ q ∈ box s.span, tone x y f q*hit (q,h) j) -
        (∑ o ∈ box s.span, tone x y e o*hit (o,l) j) *
        (∑ q ∈ box s.span, tone x y f q*hit (q,h) i)) := by
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun o ho => ?_
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [s.jet_pair ((mem_box o).mp ho) ((mem_box q).mp hq) hi hj he]
      ring
    _ = _ := by rw [hit_sum hi,hit_sum hj,hit_sum hj,hit_sum hi]; ring

theorem sound_pair (h : ∀ᶠ s in plane x y, s.feed (A s.t) = z • (s.legAt i*s.legAt j*s.base)) :
    Sound x y A (pairWave x y z i j) := by
  intro e l f h'
  apply tendsto_const_nhds.congr'
  filter_upwards [h,Sample.span_ge (size i.1),Sample.span_ge (size j.1)] with s hs hi hj
  exact (s.form_pair hi hj hs e l f h').symm

def sourceSite : Strip := (0,false)
def targetSite (a : Axis) : Strip := (shift a,true)
def exchangeTerm (a : Axis) : Family := fun t => -arm (t.site sourceSite) a
def threeTerm (a : Axis) : Family := fun t => -tripleSpin (t.site sourceSite) a
def threeSum : Family := ∑ a, threeTerm a

theorem sound_exchange (x y : ℝ) (a : Axis) :
    Sound x y (exchangeTerm a) (pairWave x y Complex.I sourceSite (targetSite a)) := by
  apply sound_pair
  filter_upwards [Sample.feed_chain [(0,a)]] with s hs
  change s.feed (-arm (s.t.site (0,false)) a) = _
  rw [← neg_one_smul ℂ,s.feed_smul]
  simp only [View.chain,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,List.length_cons,List.length_nil,zero_add,pow_one] at hs
  rw [hs,smul_smul,neg_one_mul,neg_neg]
  simp [Sample.mon,Sample.legAt,taps,ends,sourceSite,targetSite]

theorem sound_threeTerm (x y : ℝ) (a : Axis) :
    Sound x y (threeTerm a) (pairWave x y Complex.I (targetSite a) (targetSite (a+1))) := by
  apply sound_pair
  filter_upwards [Sample.feed_chain [(0,a),(0,a+1)],Sample.span_ge (size sourceSite.1),
    Sample.span_ge (size (targetSite a).1)] with s hs hi hj
  have hu := s.car hi hj
  rw [hit,ite_eq_right (by simp [sourceSite,targetSite]),zero_smul,add_eq_zero_iff_eq_neg] at hu
  change s.feed (-tripleSpin (s.t.site (0,false)) a) = _
  rw [triple_arms,neg_smul,neg_neg,s.feed_smul]
  simp only [View.chain,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,List.length_cons,List.length_nil] at hs
  rw [hs,smul_smul,neg_sq,Complex.I_sq,mul_neg_one,neg_smul]
  have hv : s.mon (taps [(0,a),(0,a+1)]) =
      -(s.legAt (targetSite a)*s.legAt (targetSite (a+1))) := by
    simp only [Sample.mon,taps,ends,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.cons_append,List.nil_append,List.prod_cons,List.prod_nil,mul_one,zero_add]
    change s.legAt sourceSite*(s.legAt (targetSite a)*(s.legAt sourceSite*s.legAt (targetSite (a+1)))) = _
    rw [← mul_assoc,hu,neg_mul,mul_assoc,← mul_assoc (s.legAt sourceSite),s.leg_sq,one_mul]
  rw [hv,neg_mul,smul_neg,neg_neg]

end PlaneSpin
end Kitaev
