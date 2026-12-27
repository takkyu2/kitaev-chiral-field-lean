module

public import Chiral.SpherePower

/-!
# Duhamel tails preserve each localized moment
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {v g b : ℝ} {F : Frame (Space L)}

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

variable {U : Obs L}

theorem Rapid.short_flow (hu : star U = -U) (h : Rapid U f) (hV : Piece i s V b)
    {t : ℝ} (ht : |t| ≤ 1) :
    Profile i (flow U t V) (fun p => shortCost f p * b * ((s:ℝ)+1)^(p+4)) := by
  have ha : (Complex.I • U).IsHermitian := by
    rw [isHermitian_iff_isSelfAdjoint,IsSelfAdjoint,star_smul,Complex.star_def,
      Complex.conj_I,hu,neg_smul,smul_neg,neg_neg]
  have hh : Rapid (Complex.I • U) f := by simpa using h.cscale Complex.I
  have he := hh.short ha hV ht
  rwa [evolve,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at he

theorem kernel_bound (n : ℕ) (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
    ‖Frequency.kernel n t‖ ≤ 1 := by
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hh : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Frequency.kernel,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ hh (by linarith [ht.1])).trans hf

open MeasureTheory in
theorem tail_apply (U V : Obs L) (n : ℕ) (M : Obs L →L[ℂ] Obs L)
    (hh : ∀ t, |t| ≤ 1 → ‖M (flow U t V)‖ ≤ a) :
    ‖M (tail U V n)‖ ≤ a := by
  rw [tail,← M.intervalIntegral_comp_comm ((weighted_cont U V n).intervalIntegrable _ _)]
  have he (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖M (weighted U V n t)‖ ≤ a := by
    rw [weighted,M.map_smul_of_tower,norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_bound n t ht)).trans
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hh _ (by rw [abs_of_pos ht.1]; exact ht.2)
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const he

theorem Rapid.tail_piece (hu : star U = -U) (h : Rapid U f) (hV : Piece i s V b)
    (n : ℕ) :
    Profile i (tail U V n) (fun p => shortCost f p * b * ((s:ℝ)+1)^(p+4)) := by
  intro p
  constructor
  · exact tail_apply U V n (ContinuousLinearMap.id ℂ _)
      (fun _ ht => (h.short_flow hu hV ht p).1)
  intro r
  rw [← le_div_iff₀ (by positivity : 0 < ((r:ℝ)+1)^p)]
  exact tail_apply _ _ _ _ (fun _ ht => (le_div_iff₀ (by positivity)).mpr
    ((h.short_flow hu hV ht p).2 r))

theorem tail_sum {α : Type} (U : Obs L) (T : Finset α) (X : α → Obs L) (n : ℕ) :
    tail U (∑ j ∈ T, X j) n = ∑ j ∈ T, tail U (X j) n := by
  unfold tail
  rw [← intervalIntegral.integral_finsetSum (f := fun j => weighted U (X j) n)
    (fun j _ => (weighted_cont _ _ _).intervalIntegrable _ _)]
  simp only [weighted,flow,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]

theorem flow_sum {α : Type} (U : Obs L) (T : Finset α) (X : α → Obs L) (t : ℝ) :
    flow U t (∑ j ∈ T, X j) = ∑ j ∈ T, flow U t (X j) := by
  simp only [flow,Finset.mul_sum,Finset.sum_mul]

end Propagation
end Kitaev
