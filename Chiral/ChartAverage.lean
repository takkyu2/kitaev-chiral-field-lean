module

public import Chiral.ChartOverlap

/-!
# Positive finite sections for absolutely summable plane kernels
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

theorem chart_convolution (T : Finset Tile) (f : Tile → ℂ) (hf : Summable f) :
    (∑ p ∈ T, ∑ q ∈ T, f (q-p)) =
      ∑' r, ((T.filter fun p => p+r ∈ T).card:ℂ) * f r := by
  let g (p r : Tile) := if p+r ∈ T then f r else 0
  have hg (p) : Summable (g p) := by
    apply hf.norm.of_norm_bounded
    intro r
    unfold g
    split
    · exact le_rfl
    simp
  have hh (p) : ∑ q ∈ T, f (q-p) = ∑' r, g p r := by
    rw [← (Equiv.subRight p).tsum_eq,tsum_eq_sum (s := T)]
    · exact Finset.sum_congr rfl fun q hq => by
        simp [g,show p+(q-p) = q by abel,hq]
    intro q hq
    simp [g,show p+(q-p) = q by abel,hq]
  simp_rw [hh]
  rw [← Summable.tsum_finsetSum (fun p _ => hg p)]
  apply tsum_congr
  intro r
  rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]

theorem chart_average {f : Tile → ℂ} (hf : Summable f) :
    Tendsto (fun L : ℕ => (∑ p ∈ chart L, ∑ q ∈ chart L, f (q-p)) / ((L:ℂ)*L))
      atTop (𝓝 (∑' r, f r)) := by
  let g (L : ℕ) (r : Tile) := (overlap L r:ℂ) * f r
  have hg (r : Tile) : Tendsto (fun L => g L r) atTop (𝓝 (f r)) := by
    simpa [g] using ((Complex.continuous_ofReal.tendsto _).comp (overlap_limit r)).mul_const (f r)
  have hb : ∀ᶠ L in atTop, ∀ r, ‖g L r‖ ≤ ‖f r‖ := by
    refine Eventually.of_forall fun L r => ?_
    unfold g
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (overlap_bounds L r).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_bounds L r).2
  apply (tendsto_tsum_of_dominated_convergence hf.norm hg hb).congr
  intro L
  rw [chart_convolution _ _ hf,← tsum_div_const]
  apply tsum_congr
  intro r
  simp only [g,overlap,meetChart,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_mul]
  ring

end Clustering
end Kitaev
