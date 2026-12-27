module

public import Chiral.AxisCycle
public import Chiral.AxisBonds
public import Chiral.FieldMirror

/-!
# All spin spectra are independent of the labelling of the three bond axes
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

open Claim

theorem carry_field (h : a ≠ b) (u : Triple) :
    Carries a b (∑ i : Site L, ∑ k, (reflectY u k:ℂ) • σ i k)
      (∑ i : Site L, ∑ k, ((u ∘ Equiv.swap a b) k:ℂ) • σ i k) := by
  apply sum_carries (sites (Equiv.swap a b))
  intro i
  apply sum_carries (Equiv.swap a b)
  intro k
  have he : (reflectY u k:ℂ) • σ i k = (u k:ℂ) • reflected i k := by
    unfold reflectY reflected
    split <;> simp
  rw [he]
  simpa using (carry_spin h i k).smul (u k)

theorem carry_spinH (h : a ≠ b) (hL : 2 ≤ L) (K : Triple) (J : ℝ) (u : Triple) (κ : ℝ) :
    Carries a b (spinH K J (reflectY u) (-κ) L)
      (spinH (K ∘ Equiv.swap a b) J (u ∘ Equiv.swap a b) κ L) := by
  simp only [spinH,H,Complex.ofReal_neg,neg_smul,← smul_neg]
  exact (((carry_K h K).neg.add ((carry_J h).smul J)).sub
    (carry_field h u)).sub ((carry_chirality h hL).smul κ)

theorem swap_levels (h : a ≠ b) (hL : 2 ≤ L) (K : Triple) (J : ℝ) (u : Triple) (κ : ℝ) :
    levels (spinH (K ∘ Equiv.swap a b) J (u ∘ Equiv.swap a b) κ L) =
    levels (spinH K J u κ L) :=
  ((carry_spinH h hL K J u κ).levels_eq h).symm.trans
    (mirror_levels hL ⟨K,J,u,κ⟩)

/-- Every axis permutation preserves every spin energy with multiplicity,
at arbitrary physical couplings and on each torus of side at least two. -/
theorem all_levels (hL : 2 ≤ L) (K : Triple) (J : ℝ) (u : Triple) (κ : ℝ)
    (π : Equiv.Perm Axis) :
    levels (spinH (K ∘ π) J (u ∘ π) κ L) = levels (spinH K J u κ L) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap π a b h ih =>
    exact (swap_levels h hL (K ∘ π) J (u ∘ π) κ).trans ih

end AxisChange
end Kitaev
