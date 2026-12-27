module

public import Chiral.JetForm
public import Chiral.PlaneOffset

/-!
# Exact identification of plane sums and the nodal tests of the gap iteration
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

theorem wave_sum (hl : Even L) (hg : nflux g = 0) (hr : 2*r < L) (p : Cell L)
    (ha : Near a) (hb : Near b) (e l : Bool) (F : Pin L → ℂ) :
    (∑ i, Soft.wavePin g a b p r e l i * F i) =
      basePhase g p r a b e * ∑ o ∈ box r,
        tone a b e o * (thread g p o * F (Wick.point (p+delta L o,l))) := by
  simp only [Soft.wavePin,ite_mul,zero_mul,← Finset.sum_filter]
  rw [box_reindex hr,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  have hs (c : Cell L) : Patch.cell (Wick.point (c,l)) = c := by cases l <;> rfl
  rw [hs,wave_eq hl hg hr p ha hb e ((mem_box _).mp ho)]
  ring

theorem expand_response (g : Gauge L) (p : Cell L) (r : ℕ) (P X : Obs L)
    (a b : ℝ) (e l f h : Bool) :
    Soft.response g a b p r P X e l f h =
      ∑ i, Soft.wavePin g a b p r e l i *
        ∑ j, Soft.wavePin g a b p r f h j * mean (plus P) (testJet g p i j X) := by
  simp only [Soft.response,Soft.contract,map_sum,map_smul,Finset.smul_sum,mean_sum,mean_smul,
    Finset.mul_sum,testJet]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace Sample
variable (s : Sample x y)

theorem response_eq (hs : s.t.flip = false) (hr : 2*r < s.t.side)
    (ha : Near a) (hb : Near b) (X : Obs s.t.side) (e l f h : Bool) :
    Soft.response s.k a b s.t.center r s.R X e l f h =
      (basePhase s.k s.t.center r a b e * basePhase s.k s.t.center r a b f) *
      s.formAt a b r X e l f h := by
  rw [expand_response,wave_sum s.even s.flat hr _ ha hb]
  simp_rw [wave_sum s.even s.flat hr _ ha hb f h]
  simp only [formAt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [s.jet_raw,View.align,View.pin,View.site,View.point_eq,View.signed,View.sign,hs,
    Bool.false_eq_true,ite_false,Bool.false_and,Bool.false_xor,one_mul]
  ring

theorem norm_response (hs : s.t.flip = false) (hr : 2*r < s.t.side)
    (ha : Near a) (hb : Near b) (X : Obs s.t.side) (e l f h : Bool) :
    ‖Soft.response s.k a b s.t.center r s.R X e l f h‖ =
      ‖s.formAt a b r X e l f h‖ := by
  rw [s.response_eq hs hr ha hb,norm_mul,norm_mul,base_unit _ _ _ ha hb,base_unit _ _ _ ha hb,
    one_mul,one_mul]

theorem at_nodes (hs : s.t.flip = false) (hr : 2*r < s.t.side)
    (ha : Near a) (hb : Near b) (X : Obs s.t.side)
    (hh : ∀ e l f h, ‖s.formAt a b r X e l f h‖ ≤ d) :
    Soft.AtNodes s.k a b s.t.center r s.R X d := by
  intro e l f h
  rw [s.norm_response hs hr ha hb]
  exact hh _ _ _ _

end Sample

end PlaneSpin
end Kitaev
