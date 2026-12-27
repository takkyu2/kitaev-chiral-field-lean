module

public import Chiral.MainStatement

/-!
# Heron identity in the normalization of the two Dirac nodes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AxisChange
open Filter Topology WeakSpin
open scoped MatrixOrder


open Claim Bloch

/-- A symmetric expression for the squared geometric factor. -/
def heron (X : Triple) :=
  let x := X 0
  let y := X 1
  let z := X 2
  (x+y+z)^3 * (-x+y+z) * (x-y+z) * (x+y-z) / (4*(x*y*z)^2)

theorem heron_formula {X : Triple} (hx : ∀ i, 0 < X i) (hs : 0 < nodeFactor X) :
    nodeFactor X ^ 2 = heron X := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hh : 0 ≤ 1 - Bloch.center (ratio X 0) (ratio X 1) ^ 2 := by
    by_contra! h
    rw [nodeFactor,strength,height,Real.sqrt_eq_zero_of_nonpos h.le,mul_zero] at hs
    exact lt_irrefl _ hs
  rw [nodeFactor,strength,mul_pow,height,Real.sq_sqrt hh]
  simp only [weight,Bloch.center,ratio,heron]
  field_simp
  ring

theorem heron_swap (X : Triple) (a b : Axis) : heron (X ∘ Equiv.swap a b) = heron X := by
  fin_cases a <;> fin_cases b <;> norm_num [heron,Equiv.swap_apply_def,Axis] <;> ring

theorem heron_symm (X : Triple) (π : Equiv.Perm Axis) : heron (X ∘ π) = heron X := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap π a b _ ih => exact (heron_swap (X ∘ π) a b).trans ih

theorem energy_le (X : Triple) (k : Axis) : X k ≤ energyUnit X := by
  unfold energyUnit
  fin_cases k
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  exact le_max_right _ _

theorem unit_symm (X : Triple) (π : Equiv.Perm Axis) :
    energyUnit (X ∘ π) = energyUnit X := by
  apply le_antisymm
  · exact max_le (max_le (energy_le X _) (energy_le X _)) (energy_le X _)
  have h (k : Axis) : X k ≤ energyUnit (X ∘ π) := by
    simpa using energy_le (X ∘ π) (π.symm k)
  exact max_le (max_le (h 0) (h 1)) (h 2)

end AxisChange
end Kitaev
