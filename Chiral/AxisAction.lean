module

public import Chiral.AxisGlobal
public import Chiral.AxisKet
public import Chiral.AxisGrid

/-!
# Reindex the lattice and apply the onsite factors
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

/-- The left side is written after reflecting the y Pauli matrix. -/
def Carries (a b : Axis) (A B : Obs L) : Prop :=
  allSites L a b * rewire (sites (Equiv.swap a b)) A = B * allSites L a b

variable {A B C D : Obs L}

theorem Carries.mul (h : Carries a b A B) (h' : Carries a b C D) :
    Carries a b (A*C) (B*D) := by
  unfold Carries at *
  rw [map_mul,← mul_assoc,h,mul_assoc,h',mul_assoc]

theorem Carries.add (h : Carries a b A B) (h' : Carries a b C D) :
    Carries a b (A+C) (B+D) := by
  unfold Carries at *
  rw [map_add,mul_add,add_mul,h,h']

theorem Carries.sub (h : Carries a b A B) (h' : Carries a b C D) :
    Carries a b (A-C) (B-D) := by
  unfold Carries at *
  rw [map_sub,mul_sub,sub_mul,h,h']

theorem Carries.neg (h : Carries a b A B) : Carries a b (-A) (-B) := by
  unfold Carries at *
  rw [map_neg,mul_neg,neg_mul,h]

theorem Carries.smul (h : Carries a b A B) (x : ℂ) : Carries a b (x • A) (x • B) := by
  unfold Carries at *
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,h]

theorem sum_carries {ι : Type} [Fintype ι] (p : Equiv.Perm ι) (X Y : ι → Obs L)
    (h : ∀ i, Carries a b (X i) (Y (p i))) :
    Carries a b (∑ i, X i) (∑ i, Y i) := by
  unfold Carries at *
  rw [map_sum,Finset.mul_sum,Finset.sum_mul]
  exact Fintype.sum_equiv p _ _ h

theorem Carries.levels_eq (h : Carries a b A B) (hn : a ≠ b) : levels A = levels B :=
  (rewire_levels _ _).symm.trans (preserve_levels (all_invertible hn) h)

theorem carry_spin (h : a ≠ b) (i : Site L) (k : Axis) :
    Carries a b (reflected i k) (σ (sites (Equiv.swap a b) i) (Equiv.swap a b k)) := by
  have hw : rewire (sites (Equiv.swap a b)) (reflected i k) =
      reflected (sites (Equiv.swap a b) i) k := by
    unfold reflected
    split <;> simp [rewire_sigma]
  unfold Carries
  rw [hw,all_action h]

end AxisChange
end Kitaev
