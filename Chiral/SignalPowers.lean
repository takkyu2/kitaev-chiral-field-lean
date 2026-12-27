module

public import Chiral.FamilyLimits

/-!
# Choosing the error exponent and the common small-coupling threshold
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

theorem signal_exponent (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    0 < 4-r*(1+τ) ∧ 4-r*(1+τ) < 1 := by
  have hr' : 0 < r := by linarith
  have he' := (lt_div_iff₀ hr').mp (show 1+τ < 4/r by linarith)
  constructor <;> linarith [mul_pos hr' ht]

theorem small_errors (hc : 0 < c) (hr : 3 ≤ r) (ht : 0 < τ) (A D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      A*q^(r*(1+τ)) ≤ c/2*q^r ∧ D*(25*q^3)^τ ≤ 1/2 := by
  have hr' : 0 < r := by linarith
  have h₀ : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := vanishing_power A (mul_pos hr' ht) h₀
  have h₂ := vanishing_power D ht (show Tendsto (fun q : ℝ => 25*q^3) (𝓝[>] 0) (𝓝 0) by
    simpa using (h₀.pow 3).const_mul 25)
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h₁.eventually_lt_const (half_pos hc)).and (h₂.eventually_lt_const (half_pos zero_lt_one)))
  refine ⟨δ,hδ,?_⟩
  intro q hq hq'
  obtain ⟨ha,hd⟩ := hh (show q ∈ Set.Ioo 0 δ from ⟨hq,hq'⟩)
  refine ⟨?_,hd.le⟩
  rw [show r*(1+τ) = r*τ+r by ring,Real.rpow_add hq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha.le (Real.rpow_nonneg hq.le _)

end Claim
end Kitaev
