module

public import Chiral.TorusBound

/-!
# Convergence of the entire spin covariance in exponentially weighted total variation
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

theorem weighted_limit (h : OnTori Q M a F) (hp : OnPlane Q M a F π Ω)
    (hh : CyclicSpin Q π Ω) (hm : 0 < M) (hf : 0 < F) (hr : 0 < localRate Q M a)
    (hs : ∀ (t : View) (X : Expr), Local (t.center,false) X.span (X.eval t))
    {t : ℝ} (ht : t < localRate Q M a) (X Y : Expr) :
    Tendsto (fun w => ∑' p, ‖pairs π Ω X Y p - sample X Y w p‖ * Real.exp (t*size p))
      (readings Q) (𝓝 0) := by
  let err (w : Reading Q) (p : Tile) :=
    ‖pairs π Ω X Y p - sample X Y w p‖ * Real.exp (t*size p)
  have hdom := summable_bound hm hf hr ht X Y
  have he (p : Tile) : Tendsto (fun w => err w p) (readings Q) (𝓝 (0:ℝ)) := by
    simpa [err] using (((sample_limit hh X Y p).const_sub (pairs π Ω X Y p)).norm.mul_const
      (Real.exp (t*size p)))
  have hb : ∀ᶠ w in readings Q, ∀ p, ‖err w p‖ ≤
      planeBound Q M a F X Y 0 p * Real.exp (t*size p) +
      planeBound Q M a F X Y 0 p * Real.exp (t*size p) := by
    filter_upwards [sample_bound h hm hf hs X Y] with w hw
    intro p
    unfold err
    rw [Real.norm_of_nonneg (by positivity),← add_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
      (hp.2 X Y 0 p) (hw p))) (Real.exp_pos _).le
  simpa [err] using tendsto_tsum_of_dominated_convergence
    (f := err) (g := fun _ => 0) (hdom.add hdom) he hb

end Clustering
end Kitaev
