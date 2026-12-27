module

public import Chiral.DuoFilter

/-!
# Variable-length normalized sums along the same two-volume time mesh
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency Paths Propagation Scale
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
variable {L : ℕ} [NeZero L] {k s m : ℕ}
variable {G : Terms d} {g : ℝ}
variable {N : ℕ → ℕ} {U V : ℕ → Items d}

def picked (U : ℕ → Items d) (f : ℕ → ℕ) : Items d := fun n z => U (f n) n z

def Uniform (U : ℕ → Items d) := ∀ f : ℕ → ℕ, Matches (picked U f)

def partialMean (N : ℕ → ℕ) (U : ℕ → Items d) (j : ℕ) : Items d :=
  fun n z => ((N n:ℝ)⁻¹) • ∑ i ∈ Finset.range (min j (N n)), U i n z

theorem Uniform.mul (hu : Uniform U) (hv : Uniform V) :
    Uniform (fun j => U j * V j) := fun f => (hu f).mul (hv f)

theorem Uniform.all (hu : Uniform U) (hf : Agrees F) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, ‖deltaTest F (U j) n‖ < ε := by
  classical
  have choice (n : ℕ) : ∃ j, (‖deltaTest F (U j) n‖ < ε → ∀ i, ‖deltaTest F (U i) n‖ < ε) := by
    by_cases h : ∀ j, ‖deltaTest F (U j) n‖ < ε
    · exact ⟨0,fun _ => h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,fun he => (hi.not_gt he).elim⟩
  choose f h using choice
  filter_upwards [Metric.tendsto_nhds.mp ((hu f).test hf) ε he] with n hn
  rw [dist_zero_right] at hn
  exact h n hn

theorem mean_bound {ι : Type} [NormedAddCommGroup ι] [NormedSpace ℝ ι]
    {f : ℕ → ι} {m : ℕ} (h : ∀ j, ‖f j‖ ≤ b) (hm : m ≤ k) :
    ‖((k:ℝ)⁻¹) • ∑ j ∈ Finset.range m, f j‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  by_cases hk : k = 0
  · simpa [hk] using hb
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ b (fun i _ => h i)).trans
  rw [nsmul_eq_mul,Finset.card_range]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hb

theorem Uniform.partialMean (hu : Uniform U) (hb : ∀ j n z, ‖U j n z‖ ≤ b) (N : ℕ → ℕ) :
    Uniform (partialMean N U) := by
  intro f
  have h₀ := (norm_nonneg _).trans (hb 0 0 false)
  refine ⟨⟨b,h₀,fun n z => mean_bound (fun i => hb i n z) (min_le_right _ _)⟩,?_⟩
  intro F hf
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu.all hf (half_pos he)] with n hn
  have hh : deltaTest F (picked (SpinLimit.partialMean N U) f) n =
      (N n:ℝ)⁻¹ • ∑ i ∈ Finset.range (min (f n) (N n)), deltaTest F (U i) n := by
    simp only [deltaTest,picked,SpinLimit.partialMean,Finset.sum_sub_distrib,← Complex.coe_smul,
      map_smul,map_sum,smul_sub]
  rw [dist_zero_right,hh]
  exact (mean_bound (fun i => (hn i).le) (min_le_right _ _)).trans_lt (half_lt_self he)

end SpinLimit
end Kitaev
