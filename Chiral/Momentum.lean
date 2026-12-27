module

public import Chiral.StringState
public import Chiral.GridBound

/-!
# Normalized Haar measure and arbitrary translates of the momentum grid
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

instance : IsProbabilityMeasure area :=
  ⟨show Measure.haarMeasure fullTorus fullTorus = 1 from Measure.haarMeasure_self⟩

instance : Measure.IsHaarMeasure area := by unfold area; infer_instance

def mark (i : ZMod L) : Circle := ⟨Grid.root i,mem_sphere_zero_iff_norm.mpr (Grid.norm_root i)⟩

def mesh (k : Cell L) : Momentum := (mark k.1,mark k.2)

theorem mesh_add (a b : Cell L) : mesh (a+b) = mesh a * mesh b := by
  apply Prod.ext <;> apply Circle.coe_injective <;> exact Grid.root_add _ _

theorem circle_dist (a b : Circle) : dist a b = ‖(a:ℂ)-(b:ℂ)‖ :=
  dist_eq_norm (a:ℂ) (b:ℂ)

theorem circle_close (z t : Circle) :
    ∃ i : ZMod L, dist (t * mark i) z ≤ 2*Real.pi/L := by
  obtain ⟨i,hi⟩ := Grid.grid_approx (L := L) (Circle.norm_coe z) (Circle.norm_coe t)
  refine ⟨i,?_⟩
  rw [circle_dist]
  exact hi

theorem mesh_close (z t : Momentum) :
    ∃ k : Cell L, dist (t * mesh k) z ≤ 2*Real.pi/L := by
  obtain ⟨i,hi⟩ := circle_close (L := L) z.1 t.1
  obtain ⟨j,hj⟩ := circle_close (L := L) z.2 t.2
  exact ⟨(i,j),by rw [Prod.dist_eq]; exact max_le hi hj⟩

theorem mesh_translate (z t : Momentum) (k : Cell L) :
    dist (t * mesh k) (z * mesh k) = dist t z := by
  rw [Prod.dist_eq,Prod.dist_eq]
  simp only [Prod.fst_mul,Prod.snd_mul,circle_dist,Circle.coe_mul,
    ← sub_mul,norm_mul,Circle.norm_coe,mul_one]

def sampleAvg (L : ℕ) [NeZero L] (f : Momentum → ℂ) (t : Momentum) :=
  (∑ k : Cell L, f (t * mesh k)) / (L:ℂ)^2

theorem shift_avg (f : Momentum → ℂ) (t : Momentum) (j : Cell L) :
    sampleAvg L f (t * mesh j) = sampleAvg L f t := by
  simp only [sampleAvg,mul_assoc,← mesh_add]
  exact congrArg (· / (L:ℂ)^2) (Equiv.sum_comp (Equiv.addLeft j) (fun i => f (t * mesh i)))

end Effective
end Kitaev
