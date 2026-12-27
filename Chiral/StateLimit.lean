module

public import Chiral.Conjugation

/-!
# Retaining an actual physical eigenspace at a parameter limit
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {A U V X Y P : Op d} {B : Frame d} {s t : ℝ}

theorem limit_vector {A : ℝ → Op d} {e : ℝ → ℝ}
    (ha : Continuous A) (he : Continuous e) (Z : Op d)
    (hh : ∀ t, 0 < t → ∃ V, Z * V = V ∧ V ≠ 0 ∧ A t * V = e t • V) :
    ∃ V, Z * V = V ∧ V ≠ 0 ∧ A 0 * V = e 0 • V := by
  let S := (Set.Icc (0:ℝ) 1) ×ˢ Metric.sphere (0:Op d) 1
  let C : Set (ℝ × Op d) := {p | Z * p.2 = p.2 ∧ A p.1 * p.2 = e p.1 • p.2}
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have hc : IsClosed C := (isClosed_eq (continuous_const.mul continuous_snd) continuous_snd).inter
    (isClosed_eq ((ha.comp continuous_fst).mul continuous_snd)
      ((he.comp continuous_fst).smul continuous_snd))
  have ht := ((hs.inter_right hc).image continuous_fst).isClosed
  have hu : Set.Ioc 0 (1:ℝ) ⊆ Prod.fst '' (S ∩ C) := by
    intro t ht
    obtain ⟨V,hz,hn,hv⟩ := hh t ht.1
    let c := ‖V‖⁻¹
    refine ⟨(t,c • V),⟨⟨⟨ht.1.le,ht.2⟩,?_⟩,?_,?_⟩,rfl⟩
    · rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hn
    · dsimp
      rw [Matrix.mul_smul,hz]
    · dsimp
      rw [Matrix.mul_smul,hv,smul_comm]
  have hz : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one
  obtain ⟨⟨t,V⟩,⟨⟨-,hm⟩,hv,hv'⟩,ht'⟩ := closure_minimal hu ht hz
  change t = 0 at ht'
  subst t
  refine ⟨V,hv,?_,hv'⟩
  change V ∈ Metric.sphere (0:Op d) 1 at hm
  intro he
  simp [he] at hm

omit [DecidableEq d] in
theorem nonzero_projection (Z : Op d) (hz : Z*V = V) (hn : V ≠ 0) (hv : A*V = s • V) :
    ∃ P, IsStarProjection P ∧ P ≠ 0 ∧ Z * P = P ∧ A * P = s • P := by
  have hu : ∃ u, V *ᵥ u ≠ 0 := by
    by_contra! hh
    exact hn (Matrix.mulVec_injective (by funext v; rw [hh,zero_mulVec]))
  obtain ⟨u,hu⟩ := hu
  let w : EuclideanSpace ℂ d := WithLp.toLp 2 (V *ᵥ u)
  have hw : w ≠ 0 := by
    intro h
    exact hu (congrArg WithLp.ofLp h)
  let v := ‖w‖⁻¹ • w
  have he : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have h₁ : Z *ᵥ v.ofLp = v.ofLp := by
    simp only [v,WithLp.ofLp_smul,Matrix.mulVec_smul,w,mulVec_mulVec,hz]
  have h₂ : A *ᵥ v.ofLp = s • v.ofLp := by
    simp only [v,WithLp.ofLp_smul,Matrix.mulVec_smul,w,mulVec_mulVec,hv,Matrix.smul_mulVec]
    rw [smul_comm]
  refine ⟨pure v,⟨?_,(pure_hermitian _).eq⟩,?_,?_,?_⟩
  · have hx : pure v *ᵥ v.ofLp = v.ofLp := by
      rw [pure_action,inner_self_eq_norm_sq_to_K,he]
      simp
    change pure v * vecMulVec v.ofLp _ = _
    rw [mul_vecMulVec,hx]
    rfl
  · intro h
    have hq := (pure_state v he).2
    simp [h] at hq
  · rw [pure,mul_vecMulVec,h₁]
  rw [pure,mul_vecMulVec,h₂,smul_vecMulVec]

end Frequency
end Kitaev
