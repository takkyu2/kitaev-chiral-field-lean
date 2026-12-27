module

public import Chiral.BallTorus
public import Chiral.ShiftReading

/-!
# Translation invariance and the limit of connected correlations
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

def expect (π : Expr → E →L[ℂ] E) (Ω : E) (X : Expr) := inner ℂ Ω (π X Ω)

def connectedPlane (π : Expr → E →L[ℂ] E) (Ω : E) (X Y : Expr) :=
  expect π Ω (X.mul Y) - expect π Ω X * expect π Ω Y

theorem expect_limit (h : CyclicSpin Q π Ω) (X : Expr) :
    Tendsto (meas X) (readings Q) (𝓝 (expect π Ω X)) := h.2.2.1 X

theorem invariant [NeBot (readings Q)] (h : CyclicSpin Q π Ω) (p : Tile) (X : Expr) :
    expect π Ω (translate p X) = expect π Ω X := by
  have ht := (expect_limit h X).comp (shift_tendsto p Q)
  apply tendsto_nhds_unique (expect_limit h _)
  exact ht.congr (fun w => (shift_meas p X w).symm)

theorem covariance_limit (h : CyclicSpin Q π Ω) (X Y : Expr) :
    Tendsto (fun w : Reading Q => covariance w.R (X.eval w.t) (Y.eval w.t))
      (readings Q) (𝓝 (connectedPlane π Ω X Y)) := by
  exact (expect_limit h (X.mul Y)).sub ((expect_limit h X).mul (expect_limit h Y))

def planeBound (Q : Input) (M a F : ℝ) (X Y : Expr) (p q : Tile) :=
  localCost Q M F X.span Y.span *
    Real.exp (-(localRate Q M a * (↑(size (q-p) - (X.span+Y.span)) : ℝ))) *
    weight X * weight Y

def OnPlane (Q : Input) (M a F : ℝ) (π : Expr → E →L[ℂ] E) (Ω : E) : Prop :=
  (∀ p X, expect π Ω (translate p X) = expect π Ω X) ∧
  ∀ X Y p q, ‖connectedPlane π Ω (translate p X) (translate q Y)‖ ≤ planeBound Q M a F X Y p q

end Clustering
end Kitaev
