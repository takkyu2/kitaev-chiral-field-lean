module

public import Chiral.JetRules
public import Chiral.MixRows

/-!
# All repeated commutators of a fermionic row with its one-particle energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {A B G E : Op n} {C D : n → Op d} {i : n} {a t u w : ℝ}

def raised (D : n → Op d) (G : Op n) (t : ℝ) : Op d := form D G - t • (1 : Op d)

theorem delta_row (h : Legs D) (hd : star D = D) (hg : Gᵀ = -G) (t : ℝ)
    (A : Op n) (i : n) :
    deltaOp (raised D G t) (row D A i) = (-2:ℝ) • row D (A*G) i := by
  have he := h.row_move A G i
  rw [hd,hg,sub_neg_eq_add,mul_add] at he
  have hh : row D (A*G+A*G) i = (2:ℝ) • row D (A*G) i := by
    simp only [Majorana.row,Matrix.add_apply,add_smul,Finset.sum_add_distrib,two_smul]
  rw [hh] at he
  rw [deltaOp,raised,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    sub_sub_sub_cancel_right,neg_smul,← he,neg_sub]

theorem row_jet (h : Legs D) (hd : star D = D) (hg : Gᵀ = -G) (t : ℝ)
    (A : Op n) (i : n) (m : ℕ) :
    jet (raised D G t) (row D A i) m = ((-2:ℝ)^m) • row D (A*G^m) i := by
  induction m with
  | zero => simp [jet]
  | succ m ih =>
    rw [jet,ih]
    have hs (H X : Op d) (s : ℝ) : deltaOp H (s • X) = s • deltaOp H X := by
      rw [deltaOp,deltaOp,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    rw [hs,delta_row h hd hg,smul_smul,pow_succ,pow_succ,mul_assoc]

omit [DecidableEq n] in
theorem other_comm (h : Pair C D) (G A : Op n) (t : ℝ) (i : n) :
    Commute (raised D G t) (row C A i) := by
  have hv (j k l : n) : Commute (star (D k) * D l) (C j) := by
    rw [Commute,SemiconjBy,(h.right k).herm.star_eq,mul_assoc,h.swap.cross,mul_neg,
      ← mul_assoc,h.swap.cross,neg_mul,neg_neg,mul_assoc]
  apply Commute.sum_right
  intro j _
  exact ((Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ =>
    (hv j k l).smul_left _).smul_left _ |>.sub_left ((Commute.one_left _).smul_left _)).smul_right _

end Shell
end Kitaev
