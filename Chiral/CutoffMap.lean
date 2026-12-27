module

public import Chiral.PhysicalCone

/-!
# Contractive localization as a continuous linear map
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Pauli
open Frequency
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C : Op (Spin ι)}


def av (i : Index ι) : Op (Spin ι) →L[ℂ] Op (Spin ι) :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℂ _ + sandwichMap (gen i) (gen i))

theorem av_apply (i : Index ι) (A : Op (Spin ι)) : av i A = average i A := rfl

theorem av_fixed {i : Index ι} (h : Commute A (gen i)) : av i A = A := by
  rw [av_apply,average,swap,h.symm.eq,mul_assoc,(reflect i).sq,mul_one,
    ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem av_star (i : Index ι) (A : Op (Spin ι)) : av i (star A) = star (av i A) := by
  rw [av_apply,av_apply,average,average,swap,swap,star_smul,star_trivial ((2:ℝ)⁻¹),star_add,
    star_mul,star_mul,show star (gen i) = gen i from σ_hermitian _ _,mul_assoc]

def project (T : List (Index ι)) : Op (Spin ι) →L[ℂ] Op (Spin ι) :=
  (T.map av).foldr ContinuousLinearMap.comp (ContinuousLinearMap.id ℂ _)

theorem project_spec (T : List (Index ι)) (A : Op (Spin ι)) :
    (∀ i, i ∈ T ∨ Commute A (gen i) → Commute (project T A) (gen i)) ∧
    ((∀ i ∈ T, Commute A (gen i)) → project T A = A) ∧
    ‖project T A‖ ≤ ‖A‖ ∧ project T (star A) = star (project T A) := by
  induction T with
  | nil => exact ⟨fun _ h => h.resolve_left (by simp),fun _ => rfl,le_rfl,rfl⟩
  | cons i T ih =>
    obtain ⟨hc,hf,hb,hs⟩ := ih
    have he (V : Op (Spin ι)) : project (i::T) V = av i (project T V) := rfl
    simp only [he]
    refine ⟨?_,?_,(average_bound _ _).trans hb,by rw [hs,av_star]⟩
    · intro j h
      by_cases hji : j = i
      · subst j; rw [av_apply]; exact (swap_sum i (project T A)).smul_left ((2:ℝ)⁻¹)
      have hh := hc j (by simpa [hji] using h)
      rw [av_apply]; exact (hh.add_left (swap_preserves i hh)).smul_left ((2:ℝ)⁻¹)
    intro h
    rw [hf (fun j hj => h j (by simp [hj])),av_fixed (h i (by simp))]

end Pauli

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

def cut (i : Site L) (r : ℕ) := project ((region i.1 r)ᶜ).toList

def loss (i : Site L) (r : ℕ) := ContinuousLinearMap.id ℂ _ - cut i r

theorem cut_spec (i : Site L) (r : ℕ) (A : Obs L) :
    Local i r (cut i r A) ∧ (Local i r A → cut i r A = A) ∧
    ‖cut i r A‖ ≤ ‖A‖ ∧ cut i r (star A) = star (cut i r A) := by
  obtain ⟨hc,hf,hn,hs⟩ := project_spec ((region i.1 r)ᶜ).toList A
  refine ⟨?_,fun h => hf (fun j hj => outside h j (by simpa using hj)),hn,hs⟩
  intro j hj
  exact all_axes (fun b => hc (j,b) (Or.inl (by
    rw [Finset.mem_toList,Finset.mem_compl,region_mem]; exact Nat.not_le_of_lt hj)))

theorem loss_le (i : Site L) (r : ℕ) (A : Obs L) : ‖loss i r A‖ ≤ 2 * ‖A‖ := by
  rw [two_mul]
  exact (norm_sub_le A _).trans (add_le_add_right (cut_spec i r A).2.2.1 _)

theorem loss_app (hb : Local i r B) (A : Obs L) : ‖loss i r A‖ ≤ 2 * ‖A-B‖ := by
  have hh : loss i r B = 0 := sub_eq_zero.mpr ((cut_spec i r B).2.1 hb).symm
  simpa only [map_sub,hh,sub_zero] using loss_le i r (A-B)

theorem loss_bracket (i : Site L) (r : ℕ) (A : Obs L) :
    ‖loss i r A‖ ≤ ∑ j ∈ (region i.1 r)ᶜ, ‖bracket (gen j) A‖ := by
  obtain ⟨B,hb,_,he,_⟩ := truncate i r A
  exact (loss_app hb _).trans (by linarith)

end Propagation
end Kitaev
