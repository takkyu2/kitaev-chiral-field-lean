module

public import Chiral.EchoBond

/-!
# Uniform Pauli degree bounds for iterated commutators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


theorem jump_add (x y u : ℝ) (A B : Family) :
    jump x y u (A+B) = jump x y u A+jump x y u B := by
  funext t
  simp only [jump,bracket,Pi.add_apply,add_mul,mul_add]; abel

theorem jump_smul (x y u : ℝ) (z : ℂ) (A : Family) :
    jump x y u (z • A) = z • jump x y u A := by
  funext t
  simp only [jump,bracket,Pi.smul_apply,smul_sub,Matrix.mul_smul,Matrix.smul_mul]

theorem jump_mul (x y u : ℝ) (A B : Family) :
    jump x y u (A*B) = jump x y u A*B+A*jump x y u B := by
  funext t
  simp only [jump,bracket,Pi.mul_apply,Pi.add_apply]
  noncomm_ring

theorem jump_one (x y u : ℝ) : jump x y u 1 = 0 := by
  funext t
  simp [jump,bracket]

theorem step_letter (hx : Near x) (hy : Near y) (u : ℝ) (i : Letter) :
    Tree 3 (12*|u|) (jump x y u (word [i])) (jump x y (-u) (mirror [i])) := by
  have ht := ((tree_defect hx hy i).mul (Tree.letter i)).scale ((u:ℂ)*(-Complex.I))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,Complex.norm_I,mul_one,
    mul_one,mul_comm |u|,star_mul',show star (u:ℂ) = (u:ℂ) by simp,star_neg,
    show star Complex.I = -Complex.I from Complex.conj_I,neg_neg] at ht
  rw [mirror,jump_smul,jump_letter,jump_letter,Complex.ofReal_neg,neg_mul _ (-Complex.I),mul_neg (u:ℂ) Complex.I,neg_neg]
  rw [mul_neg,mirror,mul_smul_comm,smul_comm ((u:ℂ)*Complex.I)] at ht
  exact ht

theorem Tree.jump_bound (hx : Near x) (hy : Near y) (u : ℝ) (h : Tree m C A B) :
    Tree (m+2) (12*|u| *m*C) (jump x y u A) (jump x y (-u) B) := by
  induction h with
  | one =>
    rw [jump_one,jump_one]
    exact zero _ (by positivity)
  | letter i =>
    simp only [Nat.cast_one,mul_one]
    exact step_letter hx hy u i
  | add _ _ ih ik =>
    rw [jump_add,jump_add,mul_add]
    exact ih.add ik
  | @mul m n c d A B X Y ha hb ih ik =>
    rw [jump_mul,jump_mul]
    have hf := ih.mul hb
    have hg := ha.mul ik
    rw [show m+2+n = m+n+2 by omega] at hf
    rw [← add_assoc] at hg
    refine (hf.add hg).weaken le_rfl ?_
    push_cast
    exact le_of_eq (by ring)
  | scale z _ ih =>
    rw [jump_smul,jump_smul]
    exact (ih.scale z).weaken le_rfl (le_of_eq (by ring))
  | weaken h ha hb ih =>
    have hc := h.nn
    exact ih.weaken (by omega) (by gcongr)

def series (x y u : ℝ) (A : Family) : ℕ → Family
  | 0 => A
  | n+1 => jump x y u (series x y u A n)

theorem series_tree (hx : Near x) (hy : Near y) (hu : 48*|u| ≤ 1) (i : Letter) (n : ℕ) :
    Tree (1+2*n) ((1/2:ℝ)^n*n.factorial)
      (series x y u (word [i]) n) (series x y (-u) (mirror [i]) n) := by
  induction n with
  | zero => simpa [series] using Tree.letter i
  | succ n ih =>
    rw [series,series]
    refine (ih.jump_bound hx hy u).weaken (by omega) ?_
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    have hh : 12*|u| *(1+2*n) ≤ (1/2:ℝ)*(n+1) := by
      nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1/2:ℝ)^n*n.factorial)).trans_eq
    ring

end PlaneSpin
end Kitaev
