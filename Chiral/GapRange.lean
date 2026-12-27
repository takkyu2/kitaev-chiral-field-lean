module

public import Chiral.GapEstimate

/-!
# Invertibility of the shifted generator below the excitation threshold
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpectralGap
open Filter
open scoped MatrixOrder

open Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {G : Submodule ℂ (E × E)} {Ω u v p q : E} {z : ℂ} {a b : ℝ}

def shifted (G : Submodule ℂ (E × E)) (z : ℂ) : G →ₗ[ℂ] E :=
  (LinearMap.snd ℂ E E - z • LinearMap.fst ℂ E E).comp G.subtype

theorem shifted_apply (w : G) : shifted G z w = w.val.2 - z • w.val.1 := rfl

theorem Data.first (h : Data G Ω a) (hz : z ≠ 0) (ha : z.re < a) (w : G) :
    ‖w.val.1‖ ≤ (margin a z)⁻¹ * ‖shifted G z w‖ :=
  (le_inv_mul_iff₀ (margin_pos hz ha)).mpr (h.lower w.property hz ha)

theorem Data.inverse_bound (h : Data G Ω a) (hz : z ≠ 0) (ha : z.re < a) :
    ∃ c, AntilipschitzWith c (shifted G z) := by
  let b := (margin a z)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (margin_pos hz ha).le
  refine ⟨⟨max b (1+‖z‖*b),hb.trans (le_max_left _ _)⟩,?_⟩
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  let w := x-y
  change ‖w‖ ≤ max b (1+‖z‖*b)*‖shifted G z w‖
  change ‖w.val‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact (h.first hz ha w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have he : w.val.2 = shifted G z w + z • w.val.1 := (sub_add_cancel _ _).symm
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.first hz ha w) (norm_nonneg z))).trans_eq
    (by unfold b; ring)

theorem Data.bijective [CompleteSpace E] (h : Data G Ω a) (hz : z ≠ 0) (ha : z.re < a) :
    Function.Bijective (shifted G z) := by
  obtain ⟨c,hc⟩ := h.inverse_bound hz ha
  refine ⟨hc.injective,LinearMap.range_eq_top.mp ?_⟩
  have : IsClosed (G : Set (E × E)) := h.closed
  let : CompleteSpace ↥G := IsClosed.completeSpace_coe
  have : IsClosed ((shifted G z).range : Set E) := by
    apply hc.isClosed_range
    exact (uniformContinuous_snd.comp uniformContinuous_subtype_val).sub
      ((uniformContinuous_fst.comp uniformContinuous_subtype_val).const_smul z)
  let : CompleteSpace ↥(shifted G z).range := IsClosed.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal'] at hf
  have hw : (f,conj z • f) ∈ G := by
    apply (h.adjoint _ _).mpr
    intro u v huv
    have hh := hf _ (LinearMap.mem_range.mpr ⟨⟨(u,v),huv⟩,rfl⟩)
    change inner ℂ f (v - z • u) = 0 at hh
    rw [inner_sub_right,inner_smul_right,sub_eq_zero] at hh
    rw [inner_smul_left,starRingEnd_self_apply,hh]
  have hn : conj z ≠ 0 := by simp [hz]
  have hr : (conj z).re < a := by simpa using ha
  have hl := h.lower hw hn hr
  rw [sub_self,norm_zero] at hl
  by_contra he
  exact (mul_pos (margin_pos hn hr) (norm_pos_iff.mpr he)).not_ge hl

end SpectralGap
end Kitaev
