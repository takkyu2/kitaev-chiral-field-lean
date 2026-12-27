module

public import Chiral.EvenSupport

/-!
# Clifford mixing with a real one-particle matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

variable {A B : Op n}

def mix (C D : n → Op d) (A : Op n) :=
  (2:ℝ)⁻¹ • ∑ i, ∑ j, A i j • (C i * D j)

omit [DecidableEq n] [DecidableEq d] in
theorem mix_def (C D : n → Op d) (A : Op n) :
    mix C D A = (2:ℝ)⁻¹ • ∑ i, C i * row D A i := by
  simp only [mix,Majorana.row,Finset.mul_sum,Matrix.mul_smul]

omit [DecidableEq d] in
theorem mix_one (C D : n → Op d) : mix C D 1 = rotor C D := by
  simp [mix_def,rotor,Majorana.row,Matrix.one_apply,ite_smul]

omit [DecidableEq n] [DecidableEq d] in
theorem mix_add (C D : n → Op d) (A B : Op n) :
    mix C D (A+B) = mix C D A + mix C D B := by
  simp only [mix,Matrix.add_apply,add_smul,Finset.sum_add_distrib,smul_add]

omit [DecidableEq n] in
theorem mix_swap (h : Pair C D) (A : Op n) : mix D C Aᵀ = -mix C D A := by
  rw [mix,Finset.sum_comm,mix]
  simp only [Matrix.transpose_apply,h.swap.cross,smul_neg,Finset.sum_neg_distrib]

omit [DecidableEq n] in
theorem mix_even (C D : n → Op d) (A : Op n) : EvenOp C D (mix C D A) := by
  intro X e hc hd
  refine (Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ fun j _ => ?_)).smul_left _
  have hh := (hc i).mul_left (hd j)
  rw [bit_pair,cross_zero] at hh
  exact hh.smul_left _

omit [DecidableEq n] in
theorem mix_star (h : Pair C D) (ha : star A = A) (hs : Aᵀ = A) :
    star (mix C D A) = -mix C D A := by
  have he (i j) : star (A i j) = A i j := by
    rw [← Matrix.star_apply,ha,← Matrix.transpose_apply A i j,hs]
  simp only [mix,star_smul,star_trivial ((2:ℝ)⁻¹),star_sum,star_mul,he,
    fun i => (h.left i).herm.star_eq,fun i => (h.right i).herm.star_eq,
    h.swap.cross,smul_neg,Finset.sum_neg_distrib]

omit [Fintype n] in
theorem mix_single (h : Pair C D) (i j k : n) :
    C i * D j * C k - C k * (C i * D j) =
      if i=k then -((2:ℝ) • D j) else 0 := by
  rw [mul_assoc,h.swap.cross,mul_neg,← mul_assoc]
  split
  next he =>
    subst k
    rw [(h.left i).sq,← mul_assoc,(h.left i).sq,one_mul,two_smul]
    abel
  next he =>
    rw [h.first i k he,neg_mul,neg_neg,mul_assoc,sub_self]

theorem mix_left (h : Pair C D) (A : Op n) (i : n) :
    mix C D A * C i - C i * mix C D A = -row D A i := by
  rw [mix,Finset.sum_comm]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib,mix_single h,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Majorana.row,smul_neg,smul_comm _ (2:ℝ),← Finset.smul_sum,
    Finset.sum_neg_distrib,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem mix_right (h : Pair C D) (hs : Aᵀ = A) (i : n) :
    mix C D A * D i - D i * mix C D A = row C A i := by
  have hh := mix_left h.swap Aᵀ i
  rwa [mix_swap h,hs,neg_mul,mul_neg,← neg_sub',neg_inj] at hh

end Shell
end Kitaev
