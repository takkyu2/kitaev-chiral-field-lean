module

public import Chiral.SilentColor
public import Chiral.SilentSum

/-!
# Determinant of the real-to-complex change of waves
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

def blue (g : Gauge L) (u : Dye L) (p : Cell L) := hue (paint u p)*phaseFix g p
def mark (g : Gauge L) (u : Dye L) (Q X : Obs L) (b : Bool) :=
  ∑ p, ∑ q, (star (blue g u p)*blue g u q)*sectorRaw g Q X b p q
def changeDet := root-star root

theorem real_flip (hp : periodic g) (u : Dye L) (b : Bool) (Q X : Obs L) :
    physicalJet g Q (realLeg u b true) (realLeg u b false) X =
      -physicalJet g Q (realLeg u b false) (realLeg u b true) X := by
  rw [real_sum hp,real_sum hp,Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
    rw [raw_swap g Q X b p q,mul_neg,mul_comm (flag g u true _)]

omit [NeZero L] in
theorem blue_pair (hp : periodic g) (u : Dye L) (p q : Cell L) :
    star (blue g u p)*blue g u q =
      (flag g u false p*flag g u false q+flag g u true p*flag g u true q)
      + root*(flag g u false p*flag g u true q)
      + star root*(flag g u true p*flag g u false q) := by
  have he (p : Cell L) : blue g u p = root*flag g u false p + star root*flag g u true p := by
    simp only [blue,hue,flag,pulse]; ring
  have hs (c : Bool) (p : Cell L) : star (flag g u c p) = flag g u c p := by
    rw [flag,star_mul',phase_star hp,pulse,Complex.star_def,Complex.conj_ofReal]
  rw [he,he,star_add,star_mul',star_mul',hs,hs,star_star]
  linear_combination
    (flag g u false p*flag g u false q+flag g u true p*flag g u true q)*root_phase +
    (flag g u false p*flag g u true q)*star_root_sq +
    (flag g u true p*flag g u false q)*root_sq

theorem mark_det (hp : periodic g) (u : Dye L) (Q X : Obs L) (b : Bool) :
    mark g u Q X b =
      changeDet*physicalJet g Q (realLeg u b false) (realLeg u b true) X := by
  let F := fun c d => physicalJet g Q (realLeg u b c) (realLeg u b d) X
  calc
    _ = (F false false + F true true)+root*F false true+star root*F true false := by
      simp only [mark,F,real_sum hp,blue_pair hp,add_mul,mul_assoc,
        Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      simp only [F,physical_repeat hp,real_flip hp,changeDet]; ring

end PlaneSpin
end Kitaev
