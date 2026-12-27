module

public import Chiral.BallReading

/-!
# Passing the ball estimate to the entire cyclic spin representation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {π : Expr → E →L[ℂ] E} {Ω : E}

theorem limit_upper [NeBot (readings Q)] (h : OnTori Q M a F)
    (hm : 0 < M) (hf : 0 < F) (hh : CyclicSpin Q π Ω)
    (hs : ∀ (t : View) (X : Expr), Local (t.center,false) X.span (X.eval t)) :
    OnPlane Q M a F π Ω := by
  refine ⟨invariant hh,?_⟩
  intro X Y p q
  apply le_of_tendsto (covariance_limit hh (translate p X) (translate q Y)).norm
  have hg : Tendsto (fun w : Reading Q => w.t.side) (readings Q) atTop := tendsto_comap
  filter_upwards [all_readings h,hg.eventually (eventually_ge_atTop (32 * X.span)),
    hg.eventually (eventually_gt_atTop (2 * size (q-p)))] with w hw h₁ h₂
  change 32 * X.span ≤ w.t.side at h₁
  have hX : Local (w.t.point p,false) X.span ((translate p X).eval w.t) := by
    rw [translated_eval]
    exact hs (based w.t p) X
  have hY : Local (w.t.point q,false) Y.span ((translate q Y).eval w.t) := by
    rw [translated_eval]
    exact hs (based w.t q) Y
  have hb := hw _ _ _ _ _ _ (by omega : X.span ≤ w.t.side/32) hX hY
  rw [outside,tile_dist w.t p q h₂] at hb
  refine hb.trans ?_
  have hc := cost_pos Q hm hf X.span Y.span
  rw [planeBound,translated_eval,translated_eval]
  apply mul_le_mul _ (eval_weight (based w.t q) Y) (norm_nonneg _) _
  · exact mul_le_mul_of_nonneg_left (eval_weight (based w.t p) X) (by positivity)
  have hx := weight_nonneg X
  positivity

end Clustering
end Kitaev
