module

public import Chiral.TorusUniform
public import Chiral.LimitsTest

/-!
# Exponential clustering and uniform convergence for the physical phase
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

open PlaneSpin SpinLimit BulkCAR Clustering

variable {Q : Input} {M e b : ℝ}

/-- Uniform finite volume bounds, mixing on the infinite plane and a uniform
limit of actual finite volume Fourier sums on the entire momentum torus. -/
theorem Phase.clusters (h : Phase Q M e b) :
    ∃ a F : ℝ, 0 < a ∧ 0 < F ∧ 0 < localRate Q M a ∧ OnTori Q M a F ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Expr → E →L[ℂ] E) (Ω : E), CyclicSpin Q π Ω →
      OnPlane Q M a F π Ω ∧
      ∀ X Y : Expr, Continuous (structureFactor π Ω X Y) ∧
        TendstoUniformly (finiteFactor X Y) (structureFactor π Ω X Y) (readings Q) ∧
        ∀ t : ℝ, t < localRate Q M a →
          Tendsto (fun w => ∑' p, ‖pairs π Ω X Y p - sample X Y w p‖ * Real.exp (t*size p))
            (readings Q) (𝓝 0) := by
  have hm := h.1.1
  obtain ⟨a,F,ha,hf,ht⟩ := tori h.1
  have hr := rate_pos Q hm ha
  refine ⟨a,F,ha,hf,hr,ht,?_⟩
  intro E _ _ _ π Ω hh
  have hp := limit_upper ht hm hf hh Expr.supported
  exact ⟨hp,fun X Y => ⟨hp.continuous hm hf hr X Y,
    uniform_fourier ht hp hh hm hf hr Expr.supported X Y,
    fun _ h' => weighted_limit ht hp hh hm hf hr Expr.supported h' X Y⟩⟩

end Claim
end Kitaev
