module

public import Chiral.JetForm

/-!
# A convergent finite nodal test for every family seen by plane probes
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
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

section
variable {α ι : Type} {F : Filter α} {u v : α → ℂ}

def Conv (F : Filter α) (u : α → ℂ) := ∃ z, Tendsto u F (𝓝 z)

theorem Conv.tends [F.NeBot] (h : Conv F u) : Tendsto u F (𝓝 (limUnder F u)) := by
  obtain ⟨z,hz⟩ := h
  rw [hz.limUnder_eq]; exact hz

theorem Conv.scale (h : Conv F u) (z : ℂ) : Conv F (fun i => z*u i) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨_,(tendsto_const_nhds (x := z)).mul hw⟩

theorem Conv.sum {T : Finset ι} {f : ι → α → ℂ} (h : ∀ i ∈ T, Conv F (f i)) :
    Conv F (fun j => ∑ i ∈ T, f i j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨_,tendsto_const_nhds⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := h i (by simp)
    obtain ⟨w,hw⟩ := ih fun j hj => h j (by simp [hj])
    simp only [Finset.sum_insert hi]
    exact ⟨_,hz.add hw⟩

theorem Conv.approx (h : ∀ ε : ℝ, 0 < ε → ∃ v, Conv F v ∧ ∀ᶠ i in F, ‖u i-v i‖ ≤ ε) :
    Conv F u := by
  have hh : Twin F u (fun i => star (u i)) := by
    apply Twin.approx
    intro ε he
    obtain ⟨v,⟨z,hz⟩,hv⟩ := h ε he
    refine ⟨v,fun i => star (v i),⟨z,hz,hz.star⟩,hv,?_⟩
    simpa only [← star_sub,norm_star] using hv
  obtain ⟨z,hz,_⟩ := hh
  exact ⟨_,hz⟩

end

def Standard (x y : ℝ) (A : Family) :=
  ∀ i j : Strip, Conv (plane x y) (fun s => s.jet i j (A s.t))

theorem Echo.standard (h : Echo A B) (hx : Near x) (hy : Near y) : Standard x y A := by
  intro i j
  obtain ⟨z,hz,_⟩ := h.seen (sensor_pair hx hy i j)
  unfold read at hz
  simp only [sensor,LinearMap.coe_mk,AddHom.coe_mk,one_mul] at hz
  exact ⟨_,hz⟩

theorem Standard.finite (hA : Standard x y A) (a b : ℝ) (r : ℕ) (e l f h : Bool) :
    Conv (plane x y) (fun s => s.formAt a b r (A s.t) e l f h) := by
  unfold Sample.formAt
  apply Conv.sum
  intro o _
  apply Conv.sum
  intro q _
  exact (hA _ _).scale _

end PlaneSpin
end Kitaev
