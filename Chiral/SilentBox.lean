module

public import Chiral.SilentOrbit
public import Chiral.SilentBlue

/-!
# Exact matching of the two readouts on a ball of radius below half the period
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

theorem on_box (hr : 2*r < L) (F : Cell L → ℂ) (h : ∀ p, r < rad 0 p → F p = 0) :
    (∑ p, F p) = ∑ o ∈ box r, F (delta L o) := by
  have hu : Set.InjOn (delta L) ↑(box r) := by
    intro o ho q hq he
    have hf := congrArg (fun p => unwrap 0 (0+p) r) he
    rwa [unwrap_delta hr _ ((mem_box _).mp ho),unwrap_delta hr _ ((mem_box _).mp hq)] at hf
  rw [← Finset.sum_image hu]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  apply h
  apply lt_of_not_ge
  intro hh
  apply hp
  exact Finset.mem_image.mpr ⟨unwrap 0 p r,(mem_box _).mpr (unwrap_size hh),by
    simpa using unwrap_back 0 p r⟩

theorem raw_empty (hL : 2 ≤ L) (hr : r < L/2) (hX : Local (0,false) r X)
    (g : Gauge L) (Q : Obs L) (b : Bool) (hp : r < rad 0 p) (q : Cell L) :
    sectorRaw g Q X b p q = 0 := by
  have he : Wick.point (p,b) ∉ pins 0 r := by
    rw [mem_pins]
    have hh : Patch.cell (Wick.point (p,b)) = p := by cases b <;> rfl
    rw [hh]; exact hp.not_ge
  rw [sectorRaw,testJet,Soft.grad_zero.mpr ((Soft.input_test hL hr hX g).small _ he),
    map_zero,mean,mul_zero,trace_zero]

namespace Orbit
variable (o : Orbit)

theorem phase_blue (q : Tile) :
    blue o.g o.u (delta o.L q) =
      tone 1 1 true q * (phaseFix o.g 0 * thread o.g 0 q) := by
  rw [blue,phase_thread o.guard.even o.guard.flat o.guard.per,true_color o.u]

theorem mark_box (hr : r < o.L/2) {X : Obs o.L} (hx : Local (0,false) r X) (b : Bool) :
    mark o.g o.u o.Q X b = diag (o.sample.formAt 1 1 r X) b := by
  have hv : 2*r < o.L := by omega
  rw [mark,on_box hv]
  · unfold diag Sample.formAt
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [on_box hv]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [o.phase_blue,o.phase_blue,star_mul',star_mul',phase_star o.guard.per,
        thread_real o.guard.even o.guard.flat,tone_star]
      erw [o.sample.jet_raw]
      have hz : (phaseFix o.g 0)*(phaseFix o.g 0) = 1 := phase_sq o.guard.per _
      simp only [sample,view,View.align,View.sign,View.signed,View.pin,View.site,View.point_eq,
        Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,Bool.false_xor,one_mul,zero_add,sectorRaw,R]
      linear_combination (tone 1 1 false v * tone 1 1 true w * thread o.g 0 v * thread o.g 0 w *
        mean (plus (averageState o.Q)) (testJet o.g 0 (Wick.point (delta o.L v,b))
          (Wick.point (delta o.L w,b)) X)) * hz
    intro q hq
    rw [raw_swap,raw_empty o.guard.size hr hx _ _ _ hq,neg_zero,mul_zero]
  intro p hp
  exact Finset.sum_eq_zero fun q _ => by rw [raw_empty o.guard.size hr hx _ _ _ hp,mul_zero]

end Orbit

end PlaneSpin
end Kitaev
