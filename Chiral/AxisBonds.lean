module

public import Chiral.AxisAction

/-!
# Kitaev and Heisenberg exchanges under a change of axes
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

omit [NeZero L] in
theorem bond_sites (π : Equiv.Perm Axis) (p : Cell L) (k : Axis) :
    (sites π (bond L p k).1, sites π (bond L p k).2) =
    bond L (cells π p) (π k) := by
  have he : ∀ q : Cell L, ∀ j : Axis, bond L q j = ((q,false),(q+offset L j,true)) :=
    fun _ _ => rfl
  simp [he,sites,cells,linear_add,linear_offset]
  abel

theorem carry_bond (h : a ≠ b) (p : Cell L) (k j : Axis) :
    Carries a b (pair (bond L p k) j)
      (pair (bond L (cells (Equiv.swap a b) p) (Equiv.swap a b k)) (Equiv.swap a b j)) := by
  rw [← bond_sites]
  have hv := (carry_spin h (bond L p k).1 j).mul (carry_spin h (bond L p k).2 j)
  have he : reflected (bond L p k).1 j * reflected (bond L p k).2 j = pair (bond L p k) j := by
    unfold reflected pair
    split <;> simp
  rw [he] at hv
  exact hv

theorem carry_K (h : a ≠ b) (K : Triple) :
    Carries a b (∑ p : Cell L, ∑ k, (K k : ℂ) • pair (bond L p k) k)
      (∑ p : Cell L, ∑ k, ((K ∘ Equiv.swap a b) k : ℂ) • pair (bond L p k) k) := by
  apply sum_carries (cells (Equiv.swap a b))
  intro p
  apply sum_carries (Equiv.swap a b)
  intro k
  simpa using (carry_bond h p k k).smul (K k)

theorem carry_J (h : a ≠ b) :
    Carries a b (∑ p : Cell L, ∑ k, ∑ j, pair (bond L p k) j)
      (∑ p : Cell L, ∑ k, ∑ j, pair (bond L p k) j) := by
  apply sum_carries (cells (Equiv.swap a b))
  intro p
  apply sum_carries (Equiv.swap a b)
  intro k
  apply sum_carries (Equiv.swap a b)
  exact carry_bond h p k

end AxisChange
end Kitaev
