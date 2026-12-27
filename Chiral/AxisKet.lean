module

public import Chiral.Spin

/-!
# Site permutations act on the computational basis
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AxisChange
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {ι : Type} [DecidableEq ι]
/-- Change the order of spin sites without changing the Pauli basis there. -/
def kets (p : Equiv.Perm ι) : Equiv.Perm (Spin ι) := Equiv.arrowCongr p (Equiv.refl _)

theorem kets_turn (p : Equiv.Perm ι) (a : Axis) (i : ι) (s : Spin ι) :
    (kets p).symm (turn (p i) a s) = turn i a ((kets p).symm s) := by
  funext j
  change turn (p i) a s (p j) = turn i a (s ∘ p) j
  by_cases hij : j = i
  · subst j
    by_cases h : a = 2 <;> simp [turn,h]
  by_cases h : a = 2 <;> simp [turn,h,hij]

theorem kets_inverse (p : Equiv.Perm ι) (a : Axis) (i : ι) (s t : Spin ι) :
    (kets p).symm t = turn i a ((kets p).symm s) ↔ t = turn (p i) a s := by
  rw [← kets_turn,(kets p).symm.injective.eq_iff]

variable [Fintype ι]

def rewire (p : Equiv.Perm ι) := Matrix.reindexAlgEquiv ℂ ℂ (kets p)

theorem rewire_levels (p : Equiv.Perm ι) (A : Op (Spin ι)) :
    levels (rewire p A) = levels A := by
  rw [rewire,Matrix.coe_reindexAlgEquiv,levels,levels,Matrix.charpoly_reindex]

theorem rewire_sigma (p : Equiv.Perm ι) (i : ι) (a : Axis) :
    rewire p (σ i a) = σ (p i) a := by
  ext t s
  rw [rewire,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
    σ_apply,σ_apply]
  simp only [kets_inverse]
  rfl

end AxisChange
end Kitaev
