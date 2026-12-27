module

public import Chiral.AxisGeometry
public import Chiral.AxisHamiltonian
public import Chiral.Identification
public import Chiral.FamilyLimits

/-!
# Axis independence of the cubic response proved from the fourth levels
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

open AxisChange

/-- The apparent distinguished z direction drops out of the node factor. -/
theorem Calibration.node_symm (h : Calibration ρ g) (hw : Window ρ X) (π : Equiv.Perm Axis) :
    nodeFactor (X ∘ π) = nodeFactor X := by
  have hu : Window ρ (X ∘ π) := fun i => hw (π i)
  have pos {Y : Triple} (hy : Window ρ Y) : 0 < nodeFactor Y := by
    obtain ⟨_,_,_,hp,_⟩ := h.2.2.2.2.2.1 Y hy
    exact zero_lt_one.trans_le hp
  have he : nodeFactor (X ∘ π)^2 = nodeFactor X^2 := by
    rw [heron_formula (hu.pos h.2.1) (pos hu),heron_symm,heron_formula (hw.pos h.2.1) (pos hw)]
  exact (sq_eq_sq₀ (pos hu).le (pos hw).le).mp he

theorem diagonal_gap_symm (X : Triple) (π : Equiv.Perm Axis) (t : ℝ) (n : ℕ) :
    fourthGap (diagonalField (X ∘ π) t 0) n = fourthGap (diagonalField X t 0) n := by
  let L := n+1+(n+1)
  have : NeZero L := ⟨by unfold L; omega⟩
  have hs : levels ((diagonalField (X ∘ π) t 0).H L) =
      levels ((diagonalField X t 0).H L) :=
    all_levels (by unfold L; omega : 2 ≤ L) X t (t • (1:Triple)) 0 π
  have he (k : ℕ) : E ((diagonalField (X ∘ π) t 0).H L) k =
      E ((diagonalField X t 0).H L) k := by rw [E,E,hs]
  exact congrArg₂ (· - ·) (he 4) (he 3)

/-- This uses the *physical* level asymptotics. No permutation law for the
effective resolvent expression or the choice of local gauge is needed. -/
theorem Directions.symmetry (h : Directions ρ g) (hg : Calibration ρ g)
    (hw : Window ρ X) (hx : energyUnit X = 1) (π : Equiv.Perm Axis) :
    g (X ∘ π) = g X := by
  have hu : Window ρ (X ∘ π) := fun i => hw (π i)
  have he : observed (X ∘ π) = observed X := by
    funext p
    rw [observed,observed,diagonal_gap_symm,hg.node_symm hw]
  have hv := h.identify hu ((unit_symm X π).trans hx)
  rw [he] at hv
  have := ordered_neBot
  exact tendsto_nhds_unique hv (h.identify hw hx)

end Claim
end Kitaev
