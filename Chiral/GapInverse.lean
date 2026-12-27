module

public import Chiral.GapRange

/-!
# A bounded inverse with explicit norm control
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

theorem Data.resolve [CompleteSpace E] (h : Data G Ω a) (hz : z ≠ 0) (ha : z.re < a) :
    Inverse G a z := by
  let F := LinearEquiv.ofBijective (shifted G z) (h.bijective hz ha)
  let B := (LinearMap.fst ℂ E E).comp (G.subtype.comp F.symm.toLinearMap)
  have he (w : E) : shifted G z (F.symm w) = w := F.apply_symm_apply w
  have hb (w : E) : ‖B w‖ ≤ (margin a z)⁻¹ * ‖w‖ := by
    have hh := h.first hz ha (F.symm w)
    rw [he] at hh
    exact hh
  let R := B.mkContinuous (margin a z)⁻¹ hb
  refine ⟨R,R.opNorm_le_bound (inv_nonneg.mpr (margin_pos hz ha).le) hb,fun w => ?_,?_⟩
  · have hv := he w
    rw [shifted_apply,sub_eq_iff_eq_add] at hv
    change ((F.symm w).val.1, w + z • (F.symm w).val.1) ∈ G
    rw [← hv]
    exact (F.symm w).property
  · intro u v huv
    let p : G := ⟨(u,v),huv⟩
    change (F.symm (F p)).val.1 = u
    exact congrArg (fun q : G => q.val.1) (F.symm_apply_apply p)

end SpectralGap
end Kitaev
