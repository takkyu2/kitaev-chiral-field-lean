module

public import Chiral.PlaneSample

/-!
# Uniform approximation of complex limits with a prescribed conjugation symmetry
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
variable {α : Type} {F : Filter α} {z w c b : ℂ} {f g : α → ℂ}


def PhaseLimit (F : Filter α) (c : ℂ) (f : α → ℂ) :=
  ∃ z, Tendsto f F (𝓝 z) ∧ star z = c*z

namespace PhaseLimit

theorem constant (h : star z = c*z) : PhaseLimit F c (fun _ => z) := ⟨z,tendsto_const_nhds,h⟩

theorem zero (F : Filter α) (c : ℂ) : PhaseLimit F c (fun _ => 0) := constant (by simp)

theorem same (h : PhaseLimit F c f) (he : ∀ᶠ i in F, f i = g i) : PhaseLimit F c g := by
  obtain ⟨z,hz,hr⟩ := h
  exact ⟨z,hz.congr' he,hr⟩

theorem add (hf : PhaseLimit F c f) (hg : PhaseLimit F c g) : PhaseLimit F c fun i => f i+g i := by
  obtain ⟨z,hz,hr⟩ := hf
  obtain ⟨w,hw,hs⟩ := hg
  exact ⟨_,hz.add hw,by rw [star_add,hr,hs,mul_add]⟩

theorem neg (hf : PhaseLimit F c f) : PhaseLimit F c fun i => -f i := by
  obtain ⟨z,hz,hr⟩ := hf
  exact ⟨_,hz.neg,by rw [star_neg,hr,mul_neg]⟩

theorem mul (hf : PhaseLimit F c f) (hg : PhaseLimit F b g) (he : c*b = w) :
    PhaseLimit F w fun i => f i*g i := by
  obtain ⟨u,hu,hr⟩ := hf
  obtain ⟨v,hv,hs⟩ := hg
  exact ⟨_,hu.mul hv,by rw [star_mul,hr,hs,← he]; ring⟩

theorem scale (hf : PhaseLimit F c f) (he : star z*c = w*z) :
    PhaseLimit F w fun i => z*f i := by
  obtain ⟨u,hu,hr⟩ := hf
  exact ⟨_,(tendsto_const_nhds (x := z)).mul hu,by
    rw [star_mul',hr,← mul_assoc,he,mul_assoc]⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → α → ℂ}
    (h : ∀ i ∈ s, PhaseLimit F c (f i)) : PhaseLimit F c fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero F c
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem approx (hh : ∀ ε : ℝ, 0 < ε → ∃ g, PhaseLimit F c g ∧ ∀ᶠ i in F, ‖f i-g i‖ ≤ ε) :
    PhaseLimit F c f := by
  by_cases h : F = ⊥
  · subst F; exact ⟨0,by simp,by simp⟩
  have := NeBot.mk h
  have hlim : ∃ z, Tendsto f F (𝓝 z) := by
    apply CompleteSpace.complete
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε he
    obtain ⟨g,⟨z,hg,_⟩,hf⟩ := hh (ε/5) (by positivity)
    refine ⟨Metric.ball z (ε/2),?_,?_⟩
    · change ∀ᶠ i in F, f i ∈ Metric.ball z (ε/2)
      filter_upwards [hf,Metric.tendsto_nhds.mp hg (ε/5) (by positivity)] with i hi hj
      rw [Metric.mem_ball]
      apply (dist_triangle _ (g i) _).trans_lt
      rw [dist_eq_norm]; linarith
    intro x hx y hy
    rw [Metric.mem_ball] at hx hy
    rw [dist_comm y] at hy
    exact (dist_triangle x z y).trans_lt (by linarith)
  obtain ⟨z,hz⟩ := hlim
  refine ⟨z,hz,?_⟩
  have hs : z ∈ closure {z : ℂ | star z = c*z} := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨g,⟨w,hw,hr⟩,hf⟩ := hh (ε/2) (by positivity)
    exact ⟨w,hr,by rw [dist_eq_norm]; exact (le_of_tendsto (hz.sub hw).norm hf).trans_lt (by linarith)⟩
  have hc : IsClosed {z : ℂ | star z = c*z} := isClosed_eq continuous_star (continuous_const.mul continuous_id)
  rw [hc.closure_eq] at hs
  exact hs

end PhaseLimit

end PlaneSpin
end Kitaev
