module

public import Chiral.Disjoint

/-!
# Control by one-site commutators, without dependence on the complement
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev


namespace Frequency

theorem bracket_le {d : Type} [Fintype d] [DecidableEq d] (X Y : Op d) :
    ‖bracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X Y) (norm_mul_le Y X)).trans_eq
    (by ring))

theorem bracket_clm {d : Type} [Fintype d] [DecidableEq d] (X : Op d) :
    ∃ f : Op d →L[ℂ] Op d, ∀ Y, f Y = bracket X Y := by
  let f : Op d →ₗ[ℂ] Op d := {
    toFun := bracket X
    map_add' := fun Y Z => by rw [bracket,mul_add,add_mul,bracket,bracket]; abel
    map_smul' := fun z Y => by simp [bracket,smul_sub] }
  exact ⟨f.toContinuousLinearMap,fun _ => rfl⟩

end Frequency

namespace Pauli
open Frequency
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C : Op (Spin ι)}


def average (i : Index ι) (A : Op (Spin ι)) := (2:ℝ)⁻¹ • (A+swap i A)

theorem swap_bound (i : Index ι) (A : Op (Spin ι)) : ‖swap i A‖ ≤ ‖A‖ := by
  unfold swap
  apply (norm_mul_le _ _).trans
  rw [gen_norm,mul_one]
  simpa only [gen_norm,one_mul] using norm_mul_le (gen i) A

theorem average_bound (i : Index ι) (A : Op (Spin ι)) : ‖average i A‖ ≤ ‖A‖ := by
  rw [average,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  have hh := (norm_add_le A _).trans (add_le_add_right (swap_bound i A) ‖A‖)
  linarith

theorem average_sub (i : Index ι) (A B : Op (Spin ι)) :
    average i (A-B) = average i A - average i B := by
  simp only [average,swap,mul_sub,sub_mul,smul_add,smul_sub]
  abel

theorem average_loss (i : Index ι) (A : Op (Spin ι)) :
    ‖A-average i A‖ ≤ ‖bracket (gen i) A‖ / 2 := by
  have he : A-average i A = (2:ℝ)⁻¹ • (gen i * bracket (gen i) A) := by
    rw [bracket,mul_sub,← mul_assoc,(reflect i).sq,one_mul,← mul_assoc,average,swap]
    module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  have hh := norm_mul_le (gen i) (bracket (gen i) A)
  rw [gen_norm,one_mul] at hh
  linarith

theorem partial_average (T : Finset (Index ι)) (A : Op (Spin ι)) :
    ∃ C, (∀ i ∈ T, Commute C (gen i)) ∧ ‖C‖ ≤ ‖A‖ ∧
      ‖A-C‖ ≤ (∑ i ∈ T, ‖bracket (gen i) A‖)/2 ∧
      (∀ i, Commute A (gen i) → Commute C (gen i)) ∧
      (A.IsHermitian → C.IsHermitian) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨C,hc,hn,he,hg,hh⟩ := ih
    have hp (j) (h : Commute C (gen j)) : Commute (average i C) (gen j) :=
      (h.add_left (swap_preserves i h)).smul_left _
    refine ⟨average i C,?_,(average_bound _ _).trans hn,?_,fun j h => hp j (hg j h),?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (swap_sum _ _).smul_left _
      exact hp j (hc j hj)
    · rw [Finset.sum_insert hi,add_div]
      apply (norm_sub_le_norm_sub_add_norm_sub A (average i A) _).trans
      rw [← average_sub]
      exact add_le_add (average_loss _ _) ((average_bound _ _).trans he)
    intro h
    have hv : (swap i C).IsHermitian := by
      unfold swap
      have hv := dress_herm (gen i) (hh h)
      rwa [dress,show star (gen i) = gen i from σ_hermitian _ _] at hv
    exact ((hh h).add hv).smul (by simp : IsSelfAdjoint ((2:ℝ)⁻¹))

theorem region_bound (S : Finset (Index ι)) (hs : ∀ j ∈ S, dual j ∈ S)
    (hA : ∀ i, i ∉ S → Commute A (gen i)) (B : Op (Spin ι)) :
    ‖bracket A B‖ ≤ ‖A‖ * ∑ i ∈ S, ‖bracket (gen i) B‖ := by
  obtain ⟨C,hc,_,he,_⟩ := partial_average S B
  have hh := (disjoint S hA (fun j hj => hc _ (hs j hj))).eq
  have hu : bracket A B = bracket A (B-C) := by
    rw [bracket,bracket,mul_sub,sub_mul,hh]; abel
  rw [hu]
  apply (bracket_le _ _).trans
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * ‖A‖)).trans_eq (by ring)

end Pauli
end Kitaev
