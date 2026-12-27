module

public import Chiral.SpinFluctuation
public import Chiral.ChartAverage

/-!
# Bulk plane waves tested on finite sets of spins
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

open Effective

theorem shift_mode (p q : Tile) (k : Momentum) :
    conj (BulkCAR.mode p k) * BulkCAR.mode q k = BulkCAR.mode (q-p) k := by
  have hh : BulkCAR.mode q k = BulkCAR.mode p k * BulkCAR.mode (q-p) k := by
    simp only [BulkCAR.mode,Prod.fst_sub,Prod.snd_sub,
      zpow_sub₀ (Circle.coe_ne_zero _)]
    have hx := zpow_ne_zero p.1 (Circle.coe_ne_zero k.1)
    have hy := zpow_ne_zero p.2 (Circle.coe_ne_zero k.2)
    field_simp
  rw [hh,← mul_assoc,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,wave_norm]
  simp

def packet (V : Tile → E) (k : Momentum) (L : ℕ) : E :=
  ∑ p ∈ chart L, BulkCAR.mode p k • V p

def fluctuation (π : Expr → E →L[ℂ] E) (Ω : E) (X : Expr) (p : Tile) :=
  fluct π Ω (translate p X)

theorem packet_mean (U V : Tile → E) (f : Tile → ℂ) (k : Momentum) (hf : Summable f)
    (hu : ∀ p q, inner ℂ (U p) (V q) = f (q-p)) :
    Tendsto (fun L : ℕ => inner ℂ (packet U k L) (packet V k L) / ((L:ℂ)*L))
      atTop (𝓝 (∑' r, f r * BulkCAR.mode r k)) := by
  have hg : Summable (fun r => f r * BulkCAR.mode r k) := by
    apply hf.norm.of_norm_bounded
    intro r
    rw [norm_mul,wave_norm,mul_one]
  apply (chart_average hg).congr
  intro L
  rw [packet,packet,sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left,inner_smul_right,hu,← mul_assoc,shift_mode,mul_comm]

end Clustering
end Kitaev
