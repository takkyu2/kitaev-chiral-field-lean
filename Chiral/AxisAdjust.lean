module

public import Chiral.AxisLocal

/-!
# Removing the Pauli sign from the transpose
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AxisChange
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b : Axis}

def reflected (i : Site L) (k : Axis) : Obs L := if k = 1 then -σ i k else σ i k

theorem avoid_y {k : Axis} (h : a ≠ b) (ha : a ≠ 1) (hb : b ≠ 1) :
    k = 1 ↔ ¬(k = a ∨ k = b) := by
  revert h ha hb
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

theorem adjust_action (h : a ≠ b) (i : Site L) (k : Axis) :
    adjust i a b * reflected i k =
      if k = a ∨ k = b then σ i k * adjust i a b else -(σ i k * adjust i a b) := by
  by_cases ha : a = 1
  · subst a
    by_cases hk : k = 1
    · subst k
      simp [adjust,reflected,σ_anticommute i h.symm]
    by_cases hb : k = b
    · subst k
      simp [adjust,reflected,h.symm]
    simp [adjust,reflected,hk,hb,σ_anticommute i (Ne.symm hb)]
  by_cases hb : b = 1
  · subst b
    by_cases hk : k = 1
    · subst k
      simp [adjust,reflected,ha,σ_anticommute i ha]
    by_cases hk' : k = a
    · subst k
      simp [adjust,reflected,ha]
    simp [adjust,reflected,ha,hk,hk',σ_anticommute i (Ne.symm hk')]
  simp [adjust,ha,hb,reflected,avoid_y h ha hb]
  split_ifs <;> grind

theorem pivot_action (h : a ≠ b) (i : Site L) (k : Axis) :
    pivot a b i * reflected i k = σ i (Equiv.swap a b k) * pivot a b i := by
  rw [pivot,mul_assoc,adjust_action h]
  split
  · rw [← mul_assoc,sum_action,ite_eq_left (by assumption),mul_assoc]
  rw [mul_neg,← mul_assoc,sum_action,ite_eq_right (by assumption),neg_mul,neg_neg,mul_assoc]

end AxisChange
end Kitaev
