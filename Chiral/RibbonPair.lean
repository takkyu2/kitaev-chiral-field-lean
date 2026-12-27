module

public import Chiral.RibbonParity

/-!
# Compression to the pair with equal longitudinal holonomy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {α β γ : Ket (Space L)} {V : Obs L} {η : ℝ}

theorem accept_pair (hu : act X α = α) : act (Kitaev.accept X) α = α := by
  rw [Kitaev.accept,act_smul,act_add,act_one,hu,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem accept_single (hu : act X α = -α) : act (Kitaev.accept X) α = 0 := by
  rw [Kitaev.accept,act_smul,act_add,act_one,hu,add_neg_cancel,smul_zero]

theorem squeeze (h : Supported a p r X) (hx : Reflection X)
    (hu : act X α = α) (hv : act X β = β) (hw : act X γ = -γ)
    (he : 0 ≤ η) (hm : ∀ Y ∈ exterior (strip a p r),
      ‖mean (pure β) Y - mean (pure α) Y‖ ≤ η^2 * ‖Y‖) :
    ∃ V : Obs L, Supported a p r V ∧ ‖V‖ ≤ 1 ∧ ‖act V α - β‖ ≤ η ∧
      act V γ = 0 ∧ act (star V) γ = 0 := by
  obtain ⟨Y,hY,hn,hy⟩ := local_transfer _ (sq_nonneg _) hm
  have hj := h.accept
  have hl : ‖Kitaev.accept X‖ ≤ 1 := IsStarProjection.norm_le _ hx.proj
  refine ⟨Kitaev.accept X * Y * Kitaev.accept X,(hj.mul hY).mul hj,?_,?_,?_,?_⟩
  · apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hl).trans
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hl)
  · rw [act_mul,act_mul,accept_pair hu]
    have hs := act_small hl (act Y α - β)
    rw [map_sub,accept_pair hv] at hs
    exact hs.trans (le_of_sq_le_sq hy he)
  · rw [act_mul,accept_single hw,map_zero]
  · rw [star_mul,star_mul,hx.proj.isSelfAdjoint.star_eq,act_mul,act_mul,accept_single hw,
      map_zero,map_zero]

theorem zero_herm (z : ℂ) (h : act X γ = 0) (hh : act (star X) γ = 0) :
    act (herm (z • X)) γ = 0 := by
  rw [herm,act_smul,act_add,star_smul,act_smul,act_smul,h,hh]
  simp

end Ribbon
end Kitaev
