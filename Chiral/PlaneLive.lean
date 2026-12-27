module

public import Chiral.PlaneLocal
public import Chiral.AllSoft

/-!
# Nonvacuity, uniform thresholds and uniqueness for the joint plane limit
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}

open Topology
variable {s : Sample x y} {m n : ℕ}


theorem plane_iff {f : Sample x y → Prop} :
    (∀ᶠ s in plane x y, f s) ↔
      ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ s : Sample x y, n ≤ s.t.side → |s.m| < δ → f s := by
  constructor
  · intro h
    obtain ⟨A,ha,B,hb,hc⟩ := mem_inf_iff.mp h
    change ∀ᶠ s in comap Sample.t large, s ∈ A at ha
    change ∀ᶠ s in comap Sample.m (𝓝 0), s ∈ B at hb
    rw [eventually_comap] at ha hb
    rw [large,eventually_comap,eventually_atTop] at ha
    obtain ⟨n,hn⟩ := ha
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hb
    refine ⟨n,δ,hδ,fun s hs hu => ?_⟩
    change s ∈ {s | f s}
    rw [hc]
    exact ⟨hn _ hs s.t rfl s rfl,hd (by simpa [Real.dist_eq] using hu : dist s.m 0 < δ) s rfl⟩
  rintro ⟨n,δ,hδ,h⟩
  filter_upwards [plane_large n,(mass_goes (x := x) (y := y)).abs.eventually
    (gt_mem_nhds (by simpa using hδ : |(0:ℝ)| < δ))] with s hs hu
  exact h s hs hu

def sampleOf (hL : 2 ≤ L) (hl : Even L) (hm : |κ| ≤ 1)
    (hP : Slice g x y κ P) (h₀ : P ≠ 0) (c : Cell L) (b : Bool) : Sample x y :=
  ⟨⟨L,c,b⟩,hl,hL,g,(hP.present h₀).1,κ,hm,P,
    Swap.pure_state hP.proj (hP.rank_one hL hl h₀),hP.support,hP.action⟩

theorem plane_witness (hx : Near x) (hy : Near y) (n : ℕ) (he : 0 < ε) :
    ∃ s : Sample x y, n ≤ s.t.side ∧ |s.m| < ε ∧ s.m ≠ 0 := by
  let L := 2*(n+2^246)
  have hL : 2^246 ≤ L := by unfold L; omega
  have hl : Even L := even_two_mul _
  have hn : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  let m := min (Patch.maxMass 80) (ε/2)
  have hm : 0 < m := lt_min (Patch.maxMass_pos _) (by positivity)
  have hb : |m| ≤ Patch.maxMass 80 := by rw [abs_of_pos hm]; exact min_le_left _ _
  obtain ⟨g,P,hp,hP⟩ := Soft.slice_choice hL hl hx hy hm.ne' hb
  exact ⟨sampleOf hn hl (hb.trans (Patch.maxMass_le _)) hp hP 0 false,
    show n ≤ L by unfold L; omega,show |m| < ε by
      rw [abs_of_pos hm]; exact (min_le_right _ _).trans_lt (by linarith),hm.ne'⟩

theorem plane_neBot (hx : Near x) (hy : Near y) : (plane x y).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨n,δ,hd,hf⟩ := plane_iff.mp (show ∀ᶠ _s in plane x y, False by simp [h])
  obtain ⟨s,hn,he,_⟩ := plane_witness hx hy n hd
  exact hf s hn he

theorem plane_unique (hx : Near x) (hy : Near y) {f : Sample x y → ℂ}
    (hz : Tendsto f (plane x y) (𝓝 z)) (hw : Tendsto f (plane x y) (𝓝 w)) : z = w := by
  have := plane_neBot hx hy
  exact tendsto_nhds_unique hz hw

end PlaneSpin
end Kitaev
