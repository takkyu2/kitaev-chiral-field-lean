module

public import Chiral.StringModes

/-!
# Uniqueness from integration against all string modes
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
variable {V W : Symbol} {a b : Fin 2} {u v : ℕ × ℕ} {ε : ℝ}
variable {f g : TrigSpace}

def torusMean (f : TrigSpace) := ∫ z, f z ∂area

theorem mean_cont : Continuous torusMean := by
  have hl : LipschitzWith 1 torusMean := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm,dist_eq_norm,torusMean,torusMean,← integral_sub
      (finite_area f.continuous) (finite_area g.continuous)]
    have hh := norm_integral_le_of_norm_le_const (μ := area)
      (f := fun z => f z - g z) (C := ‖f - g‖) (ae_of_all _ fun z => (f-g).norm_coe_le_norm z)
    simpa using hh
  exact hl.continuous

theorem square_zero (h : torusMean (star f * f) = 0) : f = 0 := by
  let r := fun z => ‖f z‖^2
  have hc : Continuous r := f.continuous.norm.pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := area) (HasCompactSupport.of_compactSpace _)
  have hz : ∫ z, r z ∂area = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero,← h,torusMean]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [r,ContinuousMap.mul_apply,ContinuousMap.star_apply,Complex.star_def]
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have ha := (integral_eq_zero_iff_of_nonneg (show 0 ≤ r from fun z => sq_nonneg _) hi).mp hz
  have he : r = 0 := (hc.ae_eq_iff_eq area (continuous_const (y := (0 : ℝ)))).mp ha
  ext1 z
  have hd : ‖f z‖^2 = 0 := congrFun he z
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd)

theorem annihilates (h : ∀ u v c, torusMean (term u v c * f) = 0)
    (hg : Trig g) : torusMean (g * f) = 0 := by
  induction hg with
  | mono u v c => exact h _ _ _
  | @add p q _ _ hp hq =>
    rw [add_mul]
    change (∫ z, (p*f) z + (q*f) z ∂area) = 0
    rw [integral_add (finite_area (p*f).continuous) (finite_area (q*f).continuous)]
    exact (congrArg₂ (· + ·) hp hq).trans (add_zero _)

theorem modes_zero (h : ∀ u v c, torusMean (term u v c * f) = 0) : f = 0 := by
  have hc : IsClosed {g : TrigSpace | torusMean (g*f) = 0} :=
    isClosed_eq (mean_cont.comp (continuous_id.mul continuous_const)) continuous_const
  have he : star f ∈ closure (trigs : Set TrigSpace) := by
    change star f ∈ trigs.topologicalClosure
    rw [trigs_dense]
    exact StarSubalgebra.mem_top
  exact square_zero (closure_minimal (fun _ hg => annihilates h hg) hc he)

end Effective
end Kitaev
