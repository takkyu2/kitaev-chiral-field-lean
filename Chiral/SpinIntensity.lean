module

public import Chiral.SpinPacket

/-!
# Positivity of the connected static structure factor at every momentum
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

theorem real_ineq {x y : ℝ} (h : x ≤ y) : (x:ℂ) ≤ (y:ℂ) := Complex.le_def.mpr ⟨h,rfl⟩

def spinWave (π : Expr → E →L[ℂ] E) (Ω : E) (X : Expr) :=
  packet (fluctuation π Ω X)

theorem OnPlane.packets (hp : OnPlane Q M a F π Ω) (h : CyclicSpin Q π Ω)
    (hm : 0 < M) (hf : 0 < F) (hr : 0 < localRate Q M a)
    (X Y : Expr) (k : Momentum) :
    Tendsto (fun L : ℕ => inner ℂ (spinWave π Ω X k L) (spinWave π Ω Y k L) / ((L:ℂ)*L))
      atTop (𝓝 (structureFactor π Ω X.adj Y k)) := by
  apply packet_mean _ _ _ _ (hp.absolute hm hf hr X.adj Y).of_norm
  intro p q
  rw [fluctuation,fluctuation,centered_inner h]
  exact hp.difference X.adj Y p q

theorem OnPlane.intensity (hp : OnPlane Q M a F π Ω) (h : CyclicSpin Q π Ω)
    (hm : 0 < M) (hf : 0 < F) (hr : 0 < localRate Q M a)
    (X : Expr) (k : Momentum) :
    0 ≤ structureFactor π Ω X.adj X k := by
  apply ge_of_tendsto (hp.packets h hm hf hr X X k)
  filter_upwards with L
  rw [inner_self_eq_norm_sq_to_K]
  have ha : (0:ℝ) ≤ ‖spinWave π Ω X k L‖^2 / ((L:ℝ)*L) := by positivity
  simpa only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast] using! real_ineq ha

end Clustering
end Kitaev
