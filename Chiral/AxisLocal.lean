module

public import Chiral.Spin

/-!
# The onsite factors of the axis transposition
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

def axisSum (i : Site L) (a b : Axis) := σ i a + σ i b

/-- Rotate the axis reversed by transposition into the fixed axis of the swap. -/
def adjust (i : Site L) (a b : Axis) : Obs L :=
  if a = 1 then σ i b else if b = 1 then σ i a else 1

def pivot (a b : Axis) (i : Site L) := axisSum i a b * adjust i a b

theorem sum_sq (h : a ≠ b) (i : Site L) :
    axisSum i a b * axisSum i a b = (2:ℂ) • (1:Obs L) := by
  rw [axisSum,add_mul,mul_add,mul_add,σ_sq,σ_sq,σ_anticommute i h,two_smul]
  abel

theorem invertible (h : a ≠ b) (i : Site L) : IsUnit (pivot a b i) := by
  have ha : IsUnit (axisSum i a b) := by
    let X := axisSum i a b
    exact ⟨⟨X,(2:ℂ)⁻¹ • X,by
      rw [Matrix.mul_smul,show X*X = (2:ℂ) • (1:Obs L) from sum_sq h i,smul_smul,
        inv_mul_cancel₀ (by norm_num),one_smul],by
      rw [Matrix.smul_mul,show X*X = (2:ℂ) • (1:Obs L) from sum_sq h i,smul_smul,
        inv_mul_cancel₀ (by norm_num),one_smul]⟩,rfl⟩
  have hb : IsUnit (adjust i a b) := by
    unfold adjust
    split_ifs
    · exact ⟨⟨_,_,σ_sq i b,σ_sq i b⟩,rfl⟩
    · exact ⟨⟨_,_,σ_sq i a,σ_sq i a⟩,rfl⟩
    exact isUnit_one
  exact ha.mul hb

theorem pivot_other {i j : Site L} (h : i ≠ j) (a b k : Axis) :
    Commute (pivot a b i) (σ j k) := by
  apply ((σ_commute h a k).add_left (σ_commute h b k)).mul_left
  unfold adjust
  split_ifs
  · exact σ_commute h _ _
  · exact σ_commute h _ _
  exact Commute.one_left _

theorem sum_action (a b : Axis) (i : Site L) (k : Axis) :
    axisSum i a b * σ i k =
      if k = a ∨ k = b then σ i (Equiv.swap a b k) * axisSum i a b
      else -(σ i (Equiv.swap a b k) * axisSum i a b) := by
  by_cases ha : k = a
  · subst k
    simp only [axisSum,Equiv.swap_apply_left,add_mul,mul_add,σ_sq,true_or,ite_true]
    exact add_comm _ _
  by_cases hb : k = b
  · subst k
    simp only [axisSum,Equiv.swap_apply_right,add_mul,mul_add,σ_sq,or_true,ite_true]
    exact add_comm _ _
  rw [ite_eq_right (not_or.mpr ⟨ha,hb⟩),Equiv.swap_apply_of_ne_of_ne ha hb,axisSum,
    add_mul,mul_add,σ_anticommute i (Ne.symm ha),σ_anticommute i (Ne.symm hb)]
  abel

end AxisChange
end Kitaev
