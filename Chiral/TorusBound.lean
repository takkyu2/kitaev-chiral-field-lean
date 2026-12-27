module

public import Chiral.TorusSample

/-!
# A volume independent majorant valid up to and including the seam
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

theorem sample_bound (h : OnTori Q M a F) (hm : 0 < M) (hf : 0 < F)
    (hs : ∀ (t : View) (X : Expr), Local (t.center,false) X.span (X.eval t)) (X Y : Expr) :
    ∀ᶠ w in readings Q, ∀ p, ‖sample X Y w p‖ ≤ planeBound Q M a F X Y 0 p := by
  have hg : Tendsto (fun w : Reading Q => w.t.side) (readings Q) atTop := tendsto_comap
  filter_upwards [all_readings h,hg.eventually (eventually_ge_atTop (32*X.span))] with w hw h₁
  change 32 * X.span ≤ w.t.side at h₁
  intro p
  by_cases hp : p ∈ chart w.t.side
  · rw [sample,ite_eq_left hp]
    have hX : Local (w.t.point 0,false) X.span ((translate 0 X).eval w.t) := by
      rw [translated_eval]
      exact hs (based w.t 0) X
    have hY : Local (w.t.point p,false) Y.span ((translate p Y).eval w.t) := by
      rw [translated_eval]
      exact hs (based w.t p) Y
    have hb := hw _ _ _ _ _ _ (by omega : X.span ≤ w.t.side/32) hX hY
    rw [outside,edge_distance w.t w.front hp] at hb
    refine hb.trans ?_
    have hc := cost_pos Q hm hf X.span Y.span
    rw [planeBound,sub_zero,translated_eval,translated_eval]
    apply mul_le_mul _ (eval_weight (based w.t p) Y) (norm_nonneg _) _
    · exact mul_le_mul_of_nonneg_left (eval_weight (based w.t 0) X) (by positivity)
    have hx := weight_nonneg X
    positivity
  rw [sample,ite_eq_right hp,norm_zero]
  exact bound_nonneg hm hf X Y 0 p

end Clustering
end Kitaev
