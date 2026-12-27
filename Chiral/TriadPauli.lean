module

public import Chiral.Microscopic
public import Chiral.SpinLift
public import Chiral.Fibres

/-!
# Three nearest B legs exactly give the Pauli chirality at one A site
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Paths Matter Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {U : Obs L}

def tip (L : ℕ) (a : Axis) : Pin L := Sum.inr (offset L a)
def operator (L : ℕ) [NeZero L] : Obs L :=
  ∑ a, tripleSpin ((0 : Cell L),false) a

theorem wire_step (hL : 2 ≤ L) (b : Bool) : wire (step b : Cell L) = Paths.link 0 b := by
  have h : (1 : ZMod L).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < L from hL)
  cases b <;> simp [wire,around,step,ex,ey,lineCell,word,h,List.range_one] <;> rfl

theorem leg_step (hL : 2 ≤ L) (b : Bool) :
    stringLeg (Sum.inr (step b : Cell L)) = Complex.I • arm ((0 : Cell L),false) (axis b) := by
  have he : edge (0 : Cell L) b = arm ((0 : Cell L),false) (axis b) := by cases b <;> rfl
  change Complex.I • (wire (step b : Cell L) * az _) = _
  rw [wire_step hL,Paths.link,zero_add,mul_assoc,(az_reflect _).sq,mul_one,he]

theorem leg_tip (hL : 2 ≤ L) (a : Axis) :
    stringLeg (tip L a) = Complex.I • arm ((0 : Cell L),false) a := by
  fin_cases a
  · exact leg_step hL false
  · exact leg_step hL true
  have hw : wire (0 : Cell L) = 1 := by simp [wire,around,word]
  change Complex.I • (wire (0 : Cell L) * az 0) = _
  rw [hw,one_mul]
  simp [arm,nbr,offset,az,sa,sb]
  rfl

theorem pair_tip (hL : 2 ≤ L) (a : Axis) :
    star (stringLeg (tip L a)) * stringLeg (tip L (a+1)) =
      Complex.I • tripleSpin ((0 : Cell L),false) a := by
  have ha : star (arm ((0 : Cell L),false) a) = arm ((0 : Cell L),false) a :=
    (arm_reflect _ _).herm.eq
  rw [leg_tip hL,leg_tip hL,star_smul,ha,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.star_def,Complex.conj_I,neg_mul,
    Complex.I_mul_I,neg_neg,one_smul,arm_product]

theorem covariance_sum (hL : 2 ≤ L) (hu : U ∈ unitary (Obs L)) (R : Obs L) :
    (∑ a, covariance U R (tip L (a+1)) (tip L a)) =
      (2:ℂ)⁻¹ * (Complex.I * mean R (dress U (operator L))) := by
  have he : dress U (operator L) =
      ∑ a, dress U (tripleSpin ((0 : Cell L),false) a) := by
    simp only [operator,dress,Finset.mul_sum,Finset.sum_mul]
  simp only [covariance,Matrix.of_apply,carried,dress_star,← dress_mul hu,pair_tip hL,
    dress_smul,mean_smul,he,mean_sum,Finset.mul_sum]

end Triad
end Kitaev
