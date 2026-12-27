module

public import Chiral.DuoClose

/-!
# Passing paired spin limits through dominated time integrals
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}
open MeasureTheory
variable {μ : Measure ℝ} {f : ℝ → ℝ} {P : ℝ → Items d}

theorem integral_match (h : ∀ t, Matches (P t))
    (hp : ∀ n z, Integrable (fun t => P t n z) μ) (hb : Integrable f μ)
    (he : ∀ n z t, ‖P t n z‖ ≤ f t) :
    Matches (d := d) (fun n z => ∫ t, P t n z ∂μ) := by
  have h₀ (t) := (norm_nonneg _).trans (he 0 false t)
  refine ⟨⟨∫ t, f t ∂μ,integral_nonneg h₀,fun n z =>
    norm_integral_le_of_norm_le hb (Eventually.of_forall (he n z))⟩,?_⟩
  intro F hf
  obtain ⟨c,hc,hf'⟩ := hf.1
  let D (n : ℕ) (z : Bool) := (F n z).toContinuousLinearMap
  have hi (n z) : Integrable (fun t => F n z (P t n z)) μ :=
    (D n z).integrable_comp (hp n z)
  have hv (n) : deltaTest F (fun n z => ∫ t, P t n z ∂μ) n =
      ∫ t, deltaTest F (P t) n ∂μ := by
    unfold deltaTest
    rw [integral_sub (hi n false) (hi n true)]
    exact congrArg₂ (· - ·) ((D n false).integral_comp_comm (hp n false)).symm
      ((D n true).integral_comp_comm (hp n true)).symm
  rw [funext hv]
  have hh : Tendsto (fun n => ∫ t, deltaTest F (P t) n ∂μ) atTop (𝓝 (∫ _t, (0:ℂ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => 2*c*f t)
      _ _ (hb.const_mul (2*c)) (Eventually.of_forall fun t => (h t).test hf)
    · exact Eventually.of_forall fun n =>
        ((hi n false).sub (hi n true)).aestronglyMeasurable
    refine Eventually.of_forall fun n => Eventually.of_forall fun t => ?_
    have ha (z) := (hf' n z _).trans (mul_le_mul_of_nonneg_left (he n z t) hc)
    exact (norm_sub_le _ _).trans ((add_le_add (ha false) (ha true)).trans_eq (by ring))
  rwa [integral_zero] at hh

theorem interval_match (h : ∀ t, Matches (P t))
    (hp : ∀ n z, Continuous (fun t => P t n z)) (he : ∀ n z t, ‖P t n z‖ ≤ c)
    (u v : ℝ) : Matches (d := d) (fun n z => ∫ t in u..v, P t n z) := by
  have hh (a b : ℝ) : Matches (d := d) (fun n z => ∫ t in Set.Ioc a b, P t n z) :=
    integral_match h (fun n z => ((hp n z).intervalIntegrable a b).1)
      ((continuous_const (y := c)).intervalIntegrable a b).1 he
  exact (hh u v).sub (hh v u)

end SpinLimit
end Kitaev
