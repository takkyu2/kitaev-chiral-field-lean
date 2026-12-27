module

public import Chiral.AxisAction
public import Chiral.Microscopic

/-!
# The cyclic three-spin term under the same axis transposition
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

theorem reversed_order (h : a ≠ b) (k : Axis) :
    Equiv.swap a b (k+1) + 1 = Equiv.swap a b k ∧
    Equiv.swap a b (k+1) + 2 = Equiv.swap a b (k+2) := by
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

theorem triple_rev (hL : 2 ≤ L) (i : Site L) (k : Axis) :
    σ (nbr i (k+1)) (k+1) * (σ i (k+2) * σ (nbr i k) k) = tripleSpin i k := by
  have hv := (triple_reflect hL i k).herm.eq
  unfold tripleSpin at hv
  simp only [conjTranspose_mul,(σ_hermitian _ _).eq] at hv
  exact hv

theorem reflected_triple (i : Site L) (k : Axis) :
    reflected (nbr i k) k * reflected i (k+2) * reflected (nbr i (k+1)) (k+1) =
    -(tripleSpin i k) := by
  fin_cases k <;> norm_num [reflected,tripleSpin,Axis,Fin.reduceFinMk,neg_mul,mul_neg]

theorem carry_triple (h : a ≠ b) (hL : 2 ≤ L) (i : Site L) (k : Axis) :
    Carries a b (-(tripleSpin i k))
      (tripleSpin (sites (Equiv.swap a b) i) (Equiv.swap a b (k+1))) := by
  have ht := ((carry_spin h (nbr i k) k).mul
    (carry_spin h i (k+2))).mul (carry_spin h (nbr i (k+1)) (k+1))
  rw [reflected_triple,sites_nbr,sites_nbr,mul_assoc] at ht
  rw [← triple_rev hL _ (Equiv.swap a b (k+1)),(reversed_order h k).1,(reversed_order h k).2]
  exact ht

theorem carry_chirality (h : a ≠ b) (hL : 2 ≤ L) :
    Carries a b (-chirality L) (chirality L) := by
  simp only [chirality,← Finset.sum_neg_distrib]
  apply sum_carries (sites (Equiv.swap a b))
  intro i
  apply sum_carries ((Equiv.addRight (1:Axis)).trans (Equiv.swap a b))
  exact carry_triple h hL i

end AxisChange
end Kitaev
