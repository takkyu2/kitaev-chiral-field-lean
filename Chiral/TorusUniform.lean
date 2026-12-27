module

public import Chiral.TorusConvergence

/-!
# Uniform convergence in momentum of microscopic connected structure factors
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

theorem uniform_fourier (h : OnTori Q M a F) (hp : OnPlane Q M a F π Ω)
    (hh : CyclicSpin Q π Ω) (hm : 0 < M) (hf : 0 < F) (hr : 0 < localRate Q M a)
    (hs : ∀ (t : View) (X : Expr), Local (t.center,false) X.span (X.eval t)) (X Y : Expr) :
    TendstoUniformly (finiteFactor X Y) (structureFactor π Ω X Y) (readings Q) := by
  have hdom : Summable (fun p => planeBound Q M a F X Y 0 p) := by
    simpa using summable_bound hm hf hr hr X Y
  have he : Tendsto (fun w => ∑' p, ‖pairs π Ω X Y p - sample X Y w p‖)
      (readings Q) (𝓝 0) := by
    simpa using weighted_limit h hp hh hm hf hr hs hr X Y
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [sample_bound h hm hf hs X Y,he.eventually_lt_const hε] with w hw hw'
  intro k
  have hx : Summable (fun p => pairs π Ω X Y p * BulkCAR.mode p k) := by
    apply hdom.of_norm_bounded
    intro p
    rw [norm_mul,wave_norm,mul_one]
    exact hp.2 X Y 0 p
  have hy : Summable (fun p => sample X Y w p * BulkCAR.mode p k) := by
    apply hdom.of_norm_bounded
    intro p
    rw [norm_mul,wave_norm,mul_one]
    exact hw p
  rw [dist_eq_norm,structureFactor,finite_tsum,← hx.tsum_sub hy]
  apply (norm_tsum_le_tsum_norm (hx.sub hy).norm).trans_lt
  simpa only [← sub_mul,norm_mul,wave_norm,mul_one] using hw'

end Clustering
end Kitaev
