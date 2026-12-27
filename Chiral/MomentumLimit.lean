module

public import Chiral.Momentum

/-!
# Uniform convergence of shifted grid averages to normalized Haar integrals
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open MeasureTheory
open scoped Topology

variable {f : Momentum → ℂ} {ε δ : ℝ}

theorem continuous_avg (hf : Continuous f) : Continuous (sampleAvg L f) := by
  unfold sampleAvg
  fun_prop

theorem finite_area (hf : Continuous f) : Integrable f area :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_avg (hf : Continuous f) :
    (∫ t, sampleAvg L f t ∂area) = ∫ t, f t ∂area := by
  have hI (k : Cell L) (_ : k ∈ Finset.univ) : Integrable (fun t => f (t * mesh k)) area :=
    finite_area (hf.comp (continuous_id.mul continuous_const))
  unfold sampleAvg
  rw [integral_div,integral_finsetSum _ hI]
  simp only [integral_mul_right_eq_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : Fintype.card (Cell L) = L^2 := by simp [Cell,ZMod.card,sq]
  rw [he,Nat.cast_pow,mul_comm]
  exact mul_div_cancel_right₀ _ (by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne L))

theorem avg_close (hu : ∀ z t, dist z t < δ → dist (f z) (f t) < ε)
    (hL : 2*Real.pi/L < δ) (z t : Momentum) :
    ‖sampleAvg L f t - sampleAvg L f z‖ ≤ ε := by
  obtain ⟨j,hj⟩ := mesh_close (L := L) z t
  rw [← shift_avg f t j,sampleAvg,sampleAvg,← sub_div,← Finset.sum_sub_distrib,norm_div,
    norm_pow,Complex.norm_natCast]
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => ε) (fun k _ =>
    (show ‖f (t * mesh j * mesh k) - f (z * mesh k)‖ ≤ ε by
      rw [← dist_eq_norm]; exact (hu _ _ (by rw [mesh_translate]; exact hj.trans_lt hL)).le))).trans
  simp [Cell,ZMod.card,sq,mul_comm]

theorem avg_limit (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ t : Momentum,
      ‖sampleAvg L f t - ∫ z, f z ∂area‖ ≤ ε := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  filter_upwards [eventually_ge_atTop N] with L hL
  intro inst t
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hδ : 2 * Real.pi / L < δ := by
    rw [div_lt_iff₀ hp,mul_comm δ]; exact (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hL))
  have h := norm_integral_le_of_norm_le_const (μ := area)
    (f := fun z => sampleAvg L f t - sampleAvg L f z)
    (C := ε) (ae_of_all _ fun z => avg_close (fun _ _ h => hu h) hδ z t)
  rw [integral_sub (integrable_const _) (finite_area (continuous_avg hf)),integral_avg hf,
    integral_const] at h
  simpa using h

end Effective
end Kitaev
