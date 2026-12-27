module

public import Chiral.PlaneJet

/-!
# Two limits interchanged by time reversal
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {α : Type} {F : Filter α} {z w : ℂ} {f g f' g' : α → ℂ}


def Twin (F : Filter α) (f g : α → ℂ) :=
  ∃ z, Tendsto f F (𝓝 z) ∧ Tendsto g F (𝓝 (star z))

namespace Twin

theorem zero (F : Filter α) : Twin F (fun _ => 0) (fun _ => 0) :=
  ⟨0,tendsto_const_nhds,by rw [star_zero]; exact tendsto_const_nhds⟩

theorem same (h : Twin F f g) (ha : f =ᶠ[F] f') (hb : g =ᶠ[F] g') : Twin F f' g' := by
  obtain ⟨z,hz,hr⟩ := h
  exact ⟨z,hz.congr' ha,hr.congr' hb⟩

theorem add (ha : Twin F f g) (hb : Twin F f' g') :
    Twin F (fun i => f i+f' i) (fun i => g i+g' i) := by
  obtain ⟨z,hz,hr⟩ := ha
  obtain ⟨w,hw,hs⟩ := hb
  exact ⟨_,hz.add hw,by rw [star_add]; exact hr.add hs⟩

theorem scale (h : Twin F f g) (z : ℂ) :
    Twin F (fun i => z*f i) (fun i => star z*g i) := by
  obtain ⟨w,hw,hr⟩ := h
  exact ⟨_,(tendsto_const_nhds (x := z)).mul hw,by
    rw [star_mul']; exact tendsto_const_nhds.mul hr⟩

theorem approx (h : ∀ ε : ℝ, 0 < ε → ∃ f' g', Twin F f' g' ∧
    (∀ᶠ i in F, ‖f i-f' i‖ ≤ ε) ∧ ∀ᶠ i in F, ‖g i-g' i‖ ≤ ε) : Twin F f g := by
  by_cases hb : F = ⊥
  · subst F; exact ⟨0,by simp,by simp⟩
  have := NeBot.mk hb
  have hlim : ∃ z, Tendsto f F (𝓝 z) := by
    apply CompleteSpace.complete
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε he
    obtain ⟨f',g',⟨z,hz,_⟩,hf,_⟩ := h (ε/5) (by positivity)
    refine ⟨Metric.ball z (ε/2),?_,?_⟩
    · change ∀ᶠ i in F, f i ∈ Metric.ball z (ε/2)
      filter_upwards [hf,Metric.tendsto_nhds.mp hz (ε/5) (by positivity)] with i hi hj
      rw [Metric.mem_ball]
      apply (dist_triangle _ (f' i) _).trans_lt
      rw [dist_eq_norm]; linarith
    intro x hx y hy
    rw [Metric.mem_ball] at hx hy
    rw [dist_comm y] at hy
    exact (dist_triangle x z y).trans_lt (by linarith)
  obtain ⟨z,hz⟩ := hlim
  refine ⟨z,hz,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨f',g',⟨w,hw,hs⟩,hf,hg⟩ := h (ε/4) (by positivity)
  have hd := le_of_tendsto (hz.sub hw).norm hf
  filter_upwards [hg,Metric.tendsto_nhds.mp hs (ε/4) (by positivity)] with i hi hj
  apply (dist_triangle _ (star w) _).trans_lt
  have ht := dist_triangle (g i) (g' i) (star w)
  rw [dist_eq_norm (g i) (g' i)] at ht
  rw [dist_comm (star w),dist_eq_norm (star z),← star_sub,norm_star]
  linarith

end Twin

end PlaneSpin
end Kitaev
