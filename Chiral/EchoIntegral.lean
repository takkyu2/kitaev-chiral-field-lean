module

public import Chiral.EchoJet

/-!
# Dominated integration of bounded plane tests
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


open MeasureTheory

instance plane_countable (x y : ℝ) : (plane x y).IsCountablyGenerated := by
  unfold plane large
  infer_instance

variable {μ : Measure ℝ} {b : ℝ → ℝ} {P Q : ℝ → Family}

theorem Seen.integral (h : ∀ r, Seen (P r) (Q r))
    (hp : ∀ t : View, Integrable (fun r => P r t) μ)
    (hq : ∀ t : View, Integrable (fun r => Q r t) μ)
    (hb : Integrable b μ)
    (he : ∀ t : View, 2 ≤ t.side → ∀ r, ‖P r t‖ ≤ b r ∧ ‖Q r t‖ ≤ b r) :
    Seen (fun t => ∫ r, P r t ∂μ) (fun t => ∫ r, Q r t ∂μ) := by
  intro x y F G hg
  choose z hz hw using fun r => h r hg
  refine ⟨∫ r, z r ∂μ,?_,?_⟩
  · obtain ⟨c,hc,hf⟩ := hg.left
    let ha (s : Sample x y) := (F s).toContinuousLinearMap
    have hv (s : Sample x y) : read F (fun t => ∫ r, P r t ∂μ) s =
        ∫ r, read F (P r) s ∂μ :=
      ((ha s).integral_comp_comm (hp s.t)).symm
    rw [funext hv]
    apply tendsto_integral_filter_of_dominated_convergence (fun r => c*b r)
      _ _ (hb.const_mul c) (Eventually.of_forall hz)
    · exact Eventually.of_forall fun s => (ha s).continuous.comp_aestronglyMeasurable
        (hp s.t).aestronglyMeasurable
    exact Eventually.of_forall fun s => Eventually.of_forall fun r =>
      (hf s _).trans (mul_le_mul_of_nonneg_left (he s.t s.big r).1 hc)
  obtain ⟨c,hc,hf⟩ := hg.right
  let ha (s : Sample x y) := (G s).toContinuousLinearMap
  have hv (s : Sample x y) : read G (fun t => ∫ r, Q r t ∂μ) s =
      ∫ r, read G (Q r) s ∂μ :=
    ((ha s).integral_comp_comm (hq s.t)).symm
  rw [funext hv,Complex.star_def,← integral_conj]
  apply tendsto_integral_filter_of_dominated_convergence (fun r => c*b r)
    _ _ (hb.const_mul c) (Eventually.of_forall hw)
  · exact Eventually.of_forall fun s => (ha s).continuous.comp_aestronglyMeasurable
      (hq s.t).aestronglyMeasurable
  exact Eventually.of_forall fun s => Eventually.of_forall fun r =>
    (hf s _).trans (mul_le_mul_of_nonneg_left (he s.t s.big r).2 hc)

theorem Seen.sub (ha : Seen A B) (hb : Seen X Y) : Seen (A-X) (B-Y) := by
  have hh : Seen (A+(-1:ℂ) • X) (B+star (-1:ℂ) • Y) := Seen.add ha (Seen.smul hb _)
  intro x y F G hg
  simpa only [star_neg,star_one,neg_smul,one_smul,sub_eq_add_neg] using hh hg

theorem Seen.interval (h : ∀ r, Seen (P r) (Q r))
    (hp : ∀ t : View, Continuous (fun r => P r t))
    (hq : ∀ t : View, Continuous (fun r => Q r t))
    (he : ∀ t : View, 2 ≤ t.side → ∀ r, ‖P r t‖ ≤ C ∧ ‖Q r t‖ ≤ C) (u v : ℝ) :
    Seen (fun t => ∫ r in u..v, P r t) (fun t => ∫ r in u..v, Q r t) := by
  have hh (a b : ℝ) : Seen (fun t => ∫ r in Set.Ioc a b, P r t)
      (fun t => ∫ r in Set.Ioc a b, Q r t) := by
    intro x y F G hg
    refine Seen.integral (μ := volume.restrict (Set.Ioc a b)) h ?_ ?_ (b := fun _ => C) ?_ he hg
    · exact fun t => ((hp t).intervalIntegrable a b).1
    · exact fun t => ((hq t).intervalIntegrable a b).1
    exact ((continuous_const (y := C)).intervalIntegrable a b).1
  intro x y F G hg
  exact Seen.sub (hh u v) (hh v u) hg

end PlaneSpin
end Kitaev
