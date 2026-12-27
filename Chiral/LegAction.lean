module

public import Chiral.Centered

/-!
# Commutators of the spectator-dressed spin operators with the kinetic energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def action (T : Op d) : Op d →ₗ[ℂ] Op d where
  toFun X := T*X-X*T
  map_add' X Y := by rw [mul_add,add_mul]; abel
  map_smul' t X := by simp [smul_sub]

def rate (b : Bool) : ℂ := if b then 2*Complex.I else -(2*Complex.I)

variable {X Y T : Op d}

theorem action_eq (T X : Op d) : action T X = T*X-X*T := rfl

theorem action_mul (T X Y : Op d) :
    action T (X*Y) = action T X*Y + X*action T Y := by
  rw [action_eq,action_eq,action_eq,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
  abel

theorem action_star (ht : star T = T) (X : Op d) :
    action T (star X) = -star (action T X) := by
  rw [action_eq,action_eq,star_sub,star_mul,star_mul,ht,neg_sub]

theorem action_one (T : Op d) : action T 1 = 0 := by rw [action_eq,mul_one,one_mul,sub_self]

theorem action_arrow (hu : Legs U) (hf : Null f) (e : ℝ) (i : Site L) :
    action (free U e) (arrow U f i) =
      ∑ j, (-(2*Complex.I*signAt i)) • arrow U f (nbr i j) := by
  have ht := congrArg star (hf.move hu e)
  rw [star_mul,star_mul,free_star hu,free_star hu.dual] at ht
  rw [arrow,attach,map_smul,action_eq,← mul_assoc,ht,mul_assoc,mul_assoc,← mul_sub,← neg_sub,
    free_move hu]
  simp only [arrow,attach,Finset.mul_sum,Matrix.mul_smul,Finset.smul_sum,mul_neg,smul_neg,
    Finset.sum_neg_distrib,neg_mul,neg_smul,smul_smul,mul_comm Complex.I]

omit [NeZero L] in
theorem rate_factor (i : Site L) (a : Axis) (b : Bool) (p : Cell L) :
    spinSign i b * (-(2*Complex.I*signAt (site i a b p))) = rate b * spinSign i (!b) := by
  cases i with | mk r u =>
    cases u <;> cases b <;> simp [site,origin,nbr,spinSign,signAt,rate]

theorem action_leg (hu : Legs U) (hf : Silent i f) (e : ℝ)
    (a : Axis) (b : Bool) (p : Cell L) :
    action (free U e) (localLeg U f i a b p) =
      rate b • ∑ j, localLeg U f i a (!b) (p + move L a j b) := by
  simp only [localLeg,map_smul,action_arrow hu hf.1,site_neighbor,Finset.smul_sum,
    smul_smul,rate_factor]

end Bath

end Defect
end Kitaev
