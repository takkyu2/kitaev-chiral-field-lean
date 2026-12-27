module

public import Chiral.SilentBox
public import Chiral.SilentBound
public import Chiral.NodeChange

/-!
# The orbital readout converges to the diagonal of the plane response
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Propagation Scale

namespace Orbit

abbrev Sheet := (o : Orbit) → Obs o.L
def watch (A : Family) : Sheet := fun o => A o.view

def Fades (U V : Sheet) :=
  ∃ c : ℝ, ∀ᶠ o in growing, ‖U o-V o‖*(o.L:ℝ)^6 ≤ c

variable {U V W : Sheet} {A : Family} {M : Table}

theorem Fades.rev (h : Fades U V) : Fades V U := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,by filter_upwards [hc] with o ho; rwa [norm_sub_rev]⟩

theorem Fades.triangle (h : Fades U V) (k : Fades V W) : Fades U W := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨c+d,?_⟩
  filter_upwards [hc,hd] with o hu hv
  apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (V o) _) (by positivity)).trans
  rw [add_mul]; exact add_le_add hu hv

theorem grows : Tendsto (fun o => (o.L:ℝ)) growing atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap

def trimmed (A : Family) : Sheet := fun o => Soft.clip 0 o.sample.span (watch A o)

theorem trim_fades (hv : Localized A 6 d) : Fades (trimmed A) (watch A) := by
  refine ⟨64*d,?_⟩
  filter_upwards [to_view.eventually hv] with o ho
  have hh := ho.tail o.sample.span
  rw [one_pow,mul_one] at hh
  have he : (o.L:ℝ) ≤ 2*((o.sample.span:ℝ)+1) := by
    have hn : o.L ≤ 2*(o.sample.span+1) := by
      change o.L ≤ 2*(o.L/2-1+1)
      have := o.guard.even
      obtain ⟨l,hl⟩ := this
      omega
    exact_mod_cast hn
  rw [norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 6)
    (norm_nonneg _)).trans
  change ‖loss (o.view.center,false) o.sample.span (A o.view)‖*_ ≤ _
  rw [mul_pow]
  linarith only [hh]

theorem Fades.test (hh : Fades U V) (b : Bool)
    (hz : Tendsto (fun o => mark o.g o.u o.Q (V o) b) growing (𝓝 z)) :
    Tendsto (fun o => mark o.g o.u o.Q (U o) b) growing (𝓝 z) := by
  obtain ⟨c,hc⟩ := hh
  have he : Tendsto (fun o => 16*c/(o.L:ℝ)^2) growing (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp grows)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc,he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hz _ (half_pos hε)] with o ho ht hs
  apply (dist_triangle _ (mark o.g o.u o.Q (V o) b) _).trans_lt
  apply (add_lt_add _ hs).trans_eq (add_halves ε)
  rw [dist_eq_norm]
  apply (o.mark_sub _ _ _).trans_lt
  apply lt_of_le_of_lt _ ht
  have hp : 0 < (o.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ho]

theorem to_diag (ha : Sound 1 1 A M) (hv : Localized A 6 d) (b : Bool) :
    Tendsto (fun o => mark o.g o.u o.Q (watch A o) b) growing (𝓝 (diag M b)) := by
  apply (trim_fades hv).rev.test
  have ht : Tendsto (fun o => o.sample.span) growing atTop :=
    tendsto_atTop.2 fun r => to_plane.eventually (Sample.span_ge _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [to_view.eventually hv,((allowance_goes d 0).comp ht).eventually
    (gt_mem_nhds (half_pos hε)),Metric.tendsto_nhds.mp ((ha false b true b).comp to_plane) _
      (half_pos hε)] with o ho hu hs
  apply (dist_triangle _ (o.sample.sound A false b true b) _).trans_lt
  apply (add_lt_add _ hs).trans_eq (add_halves ε)
  rw [trimmed,o.mark_box o.sample.span_lt (cut_spec _ _ _).1,dist_eq_norm]
  exact (o.sample.clip_cost near_one near_one (m := 0) (X := watch A o) ho _ false b true b).trans_lt hu

end Orbit

end PlaneSpin
end Kitaev
