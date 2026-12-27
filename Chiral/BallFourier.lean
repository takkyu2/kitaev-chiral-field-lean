module

public import Chiral.BallSeries

/-!
# Exponential moments and continuity of the static connected structure factor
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {π : Expr → E →L[ℂ] E} {Ω : E}

open Real (exp)
open Effective

def pairs (π : Expr → E →L[ℂ] E) (Ω : E) (X Y : Expr) (p : Tile) :=
  connectedPlane π Ω (translate 0 X) (translate p Y)

def structureFactor (π : Expr → E →L[ℂ] E) (Ω : E) (X Y : Expr) (k : Momentum) :=
  ∑' p : Tile, pairs π Ω X Y p * BulkCAR.mode p k

theorem OnPlane.exponential (h : OnPlane Q M a F π Ω) (hm : 0 < M) (hf : 0 < F)
    (hr : 0 < localRate Q M a) {t : ℝ} (ht : t < localRate Q M a) (X Y : Expr) :
    Summable (fun p => ‖pairs π Ω X Y p‖ * exp (t*size p)) := by
  apply (summable_bound hm hf hr ht X Y).of_norm_bounded
  intro p
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (h.2 X Y 0 p) (Real.exp_pos _).le

theorem OnPlane.absolute (h : OnPlane Q M a F π Ω) (hm : 0 < M) (hf : 0 < F)
    (hr : 0 < localRate Q M a) (X Y : Expr) :
    Summable (fun p => ‖pairs π Ω X Y p‖) := by
  simpa using h.exponential hm hf hr hr X Y

theorem wave_norm (p : Tile) (k : Momentum) : ‖BulkCAR.mode p k‖ = 1 := by
  simp [BulkCAR.mode,norm_zpow,Circle.norm_coe]

theorem wave_continuous (p : Tile) : Continuous (BulkCAR.mode p) := by
  have h₁ : Continuous (fun k : Momentum => (k.1:ℂ)) := by fun_prop
  have h₂ : Continuous (fun k : Momentum => (k.2:ℂ)) := by fun_prop
  exact (h₁.zpow₀ p.1 (fun _ => Or.inl (Circle.coe_ne_zero _))).mul
    (h₂.zpow₀ p.2 (fun _ => Or.inl (Circle.coe_ne_zero _)))

theorem OnPlane.continuous (h : OnPlane Q M a F π Ω) (hm : 0 < M) (hf : 0 < F)
    (hr : 0 < localRate Q M a) (X Y : Expr) :
    Continuous (structureFactor π Ω X Y) := by
  exact continuous_tsum (f := fun p k => pairs π Ω X Y p * BulkCAR.mode p k)
    (fun p => continuous_const.mul (wave_continuous p)) (h.absolute hm hf hr X Y)
    (by intro p k; rw [norm_mul,wave_norm,mul_one])

end Clustering
end Kitaev
