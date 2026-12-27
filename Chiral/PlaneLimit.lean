module

public import Chiral.PlanePoint

/-!
# A common limit, uniform in the choice of star and vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def HasLimit {V : Type} [TopologicalSpace V] (f : Point → V) := ∃ z, Tendsto f world (𝓝 z)

theorem constant {V : Type} [TopologicalSpace V] (c : V) : HasLimit fun _ => c :=
  ⟨c,tendsto_const_nhds⟩

theorem identical {V : Type} [TopologicalSpace V] {f g : Point → V}
    (h : HasLimit f) (he : ∀ᶠ s in world, f s = g s) : HasLimit g := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.congr' he⟩

theorem from_approx {V : Type} [NormedAddCommGroup V] [CompleteSpace V] {f : Point → V}
    (hh : ∀ ε : ℝ, 0 < ε → ∃ g, HasLimit g ∧ ∀ᶠ p in world, ‖f p - g p‖ ≤ ε) :
    HasLimit f := by
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨g,⟨c,hg⟩,hf⟩ := hh (ε/5) (by positivity)
  refine ⟨Metric.ball c (ε/2),?_,?_⟩
  · change ∀ᶠ p in world, f p ∈ Metric.ball c (ε/2)
    filter_upwards [hf,Metric.tendsto_nhds.mp hg (ε/5) (by positivity)] with p hp hq
    rw [Metric.mem_ball]
    apply (dist_triangle _ (g p) _).trans_lt
    rw [dist_eq_norm]
    linarith
  intro x hx y hy
  rw [Metric.mem_ball] at hx hy
  rw [dist_comm y] at hy
  exact (dist_triangle x c y).trans_lt (by linarith)

theorem HasLimit.add {V : Type} [NormedAddCommGroup V] {f g : Point → V}
    (h : HasLimit f) (k : HasLimit g) : HasLimit (fun p => f p + g p) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨_,hc.add hd⟩

theorem HasLimit.sub {V : Type} [NormedAddCommGroup V] {f g : Point → V}
    (h : HasLimit f) (k : HasLimit g) : HasLimit (fun p => f p - g p) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨_,hc.sub hd⟩

theorem HasLimit.mul {V : Type} [NormedRing V] {f g : Point → V}
    (h : HasLimit f) (k : HasLimit g) : HasLimit (fun p => f p * g p) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨_,hc.mul hd⟩

theorem HasLimit.cast {f : Point → ℝ} (h : HasLimit f) : HasLimit (fun p => (f p:ℂ)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨_,Complex.continuous_ofReal.continuousAt.tendsto.comp hc⟩

theorem HasLimit.realPart {f : Point → ℂ} (h : HasLimit f) : HasLimit (fun p => (f p).re) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨_,Complex.continuous_re.continuousAt.tendsto.comp hc⟩

end Plane

end Defect
end Kitaev
