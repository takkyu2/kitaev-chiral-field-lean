module

public import Chiral.CellSupport

/-!
# Volume-independent factorial estimate for repeated spin commutators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths Propagation Pauli WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {L : ℕ} [NeZero L] {p q : Cell L} {m n k r : ℕ}
variable {S : Finset (Cell L)} {X Y H : Obs L} {u a b : ℝ}

def ad (H : Obs L) : Module.End ℂ (Obs L) where
  toFun X := bracket H X
  map_add' := by intros; unfold bracket; rw [mul_add,add_mul]; abel
  map_smul' := by
    intro z X
    rw [bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
    rfl

theorem ad_apply (H X : Obs L) : ad H X = bracket H X := rfl

def speed (Q : Input) := 512 * strength Q.K Q.J Q.h Q.κ

theorem speed_nn (Q : Input) : 0 ≤ speed Q := by
  unfold speed strength
  positivity

theorem iter_bound (Q : Input) (h : OnCells S X) (hm : S.card ≤ 16*m) (n : ℕ) :
    ‖(ad (Q.H L) ^ n) X‖ ≤ (speed Q)^n * m.ascFactorial n * ‖X‖ := by
  have h₀ := speed_nn Q
  induction n generalizing S X m with
  | zero => simp
  | succ n ih =>
    let V := Propagation.center Q.K Q.J Q.h Q.κ (L := L)
    let a := strength Q.K Q.J Q.h Q.κ
    have ha : 0 ≤ a := (center_piece Q.K Q.J Q.h Q.κ (0:Cell L)).nonneg
    have hh (p : Cell L) : ‖(ad (Q.H L)^n) (bracket (V p) X)‖ ≤
        speed Q ^ n * (m+1).ascFactorial n * (2*a*‖X‖) := by
      have hu := center_piece Q.K Q.J Q.h Q.κ p
      apply (ih (h.more hu.loc) (increase hm p)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (bracket_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu.size (by norm_num)) (norm_nonneg _))
    rw [pow_succ,mul_apply_eq_comp,ad_apply,h.split,map_sum]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun p _ => hh p)).trans
    rw [nsmul_eq_mul]
    have hc : ((neighbors S).card:ℝ) ≤ (16*m:ℝ)*16 := by
      exact_mod_cast (neighbor_bound S).trans (Nat.mul_le_mul_right 16 hm)
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    have he : m.ascFactorial (n+1) = m*(m+1).ascFactorial n :=
      (Nat.succ_ascFactorial m n).symm
    rw [he,Nat.cast_mul,pow_succ,show speed Q = 512*a from rfl]
    ring

theorem factorial_bound (Q : Input) (h : OnCells S X) (hm : S.card ≤ 16*m) (n : ℕ) :
    ‖(ad (Q.H L) ^ n) X‖ ≤ (2*speed Q)^n * n.factorial * (2^m*‖X‖) := by
  have h₀ := speed_nn Q
  have he : (m.ascFactorial n:ℝ) ≤ (n.factorial:ℝ)*2^(m+n) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    exact_mod_cast (Nat.mul_le_mul_left (n.factorial)
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  apply (iter_bound Q h hm n).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (norm_nonneg _)).trans_eq
  rw [pow_add,mul_pow]
  ring

end GNS
end Kitaev
