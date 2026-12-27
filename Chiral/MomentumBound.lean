module

public import Chiral.BallPhase
public import Chiral.SpinSumRule
public import Chiral.FourthPlane

/-!
# Observable spin intensities for the full microscopic phase
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

open PlaneSpin SpinLimit BulkCAR Clustering Effective
variable {Q : Input} {M e b : ℝ}

/-- Real nonnegative spin intensities at every momentum. The energy sum of
the same local probe controls its intensity with the full lower gap bound. -/
theorem Phase.structure_factors (h : Phase Q M e b) :
    ∃ S : Expr → Expr → Momentum → ℂ,
      (∀ X Y, Continuous (S X Y) ∧ TendstoUniformly (finiteFactor X Y) (S X Y) (readings Q)) ∧
      ∀ X k, 0 ≤ S X.adj X k ∧ (upperGap Q:ℂ) * S X.adj X k ≤ S X.adj (derivation Q X) k := by
  obtain ⟨E,hn,hi,hc,π,Ω,H,hw,hs,hΩ,hd,hb,-⟩ := h.upper_plane
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hb
  obtain ⟨a,F,_,hf,hr,_,hf'⟩ := h.clusters
  obtain ⟨hp,hl⟩ := hf' π Ω hw
  have ha (X) : (π X Ω,π (derivation Q X) Ω) ∈ H.graph := by
    simpa only [map_zero,add_zero] using hd X _ _ hΩ
  exact ⟨structureFactor π Ω,fun X Y => ⟨(hl X Y).1,(hl X Y).2.1⟩,
    fun X k => ⟨hp.intensity hw h.1.1 hf hr X k,
      hp.energy hw h.1.1 hf hr hs hΩ ha hb X k⟩⟩

end Claim
end Kitaev
