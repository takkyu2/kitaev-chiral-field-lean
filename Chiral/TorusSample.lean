module

public import Chiral.BallFourier
public import Chiral.TorusChart

/-!
# Finite connected structure factors of the microscopic spin state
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

open Effective

/-- One evaluation per cell. Zero extends the correlations to the plane. -/
def sample (X Y : Expr) (w : Reading Q) (p : Tile) : ℂ :=
  if p ∈ chart w.t.side then
    covariance w.R ((translate 0 X).eval w.t) ((translate p Y).eval w.t)
  else 0

def finiteFactor (X Y : Expr) (w : Reading Q) (k : Momentum) : ℂ :=
  ∑ p ∈ chart w.t.side,
    covariance w.R ((translate 0 X).eval w.t) ((translate p Y).eval w.t) * BulkCAR.mode p k

theorem finite_tsum (X Y : Expr) (w : Reading Q) (k : Momentum) :
    finiteFactor X Y w k = ∑' p : Tile, sample X Y w p * BulkCAR.mode p k := by
  rw [tsum_eq_sum (s := chart w.t.side)]
  · exact Finset.sum_congr rfl fun p hp => by simp only [sample,ite_eq_left hp]
  intro p hp
  simp only [sample,ite_eq_right hp,zero_mul]

theorem sample_limit (h : CyclicSpin Q π Ω) (X Y : Expr) (p : Tile) :
    Tendsto (fun w => sample X Y w p) (readings Q) (𝓝 (pairs π Ω X Y p)) := by
  apply (covariance_limit h (translate 0 X) (translate p Y)).congr'
  have hg : Tendsto (fun w : Reading Q => w.t.side) (readings Q) atTop := tendsto_comap
  filter_upwards [hg.eventually (eventually_gt_atTop (2*size p))] with w hw
  exact (ite_eq_left (chart_inside hw)).symm

end Clustering
end Kitaev
