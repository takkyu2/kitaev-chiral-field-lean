module

public import Chiral.SilentOrbit
public import Chiral.SilentBlue

/-!
# Continuity of all-site readouts in a rapidly small remainder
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

omit [NeZero L] in
theorem blue_norm (hp : periodic g) (u : Dye L) (p : Cell L) : ‖blue g u p‖ ≤ 2 := by
  rw [blue,norm_mul,phase_unit hp,mul_one,hue]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_star,root,norm_node near_one near_one,one_mul,one_mul]
  exact (add_le_add (pulse_le u false p) (pulse_le u true p)).trans (by norm_num)

theorem one_grad (L : ℕ) [NeZero L] (i : Pin L) (e : Bit)
    (U : Op (Space L ⊕ Space L)) : ‖Soft.grad (gamma leg i) e U‖ ≤ 2*‖U‖ := by
  rw [Soft.grad_def,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Soft.unit_sign,one_mul]
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [Matter.unit_norm (((gamma_graded (legs L)).gen _).unit),one_mul,mul_one]

namespace Orbit
variable (o : Orbit)

theorem raw_bound (X : Obs o.L) (b : Bool) (p q : Cell o.L) :
    ‖sectorRaw o.g o.Q X b p q‖ ≤ 4*‖X‖ := by
  apply (norm_mean_le o.sample.plusR _).trans
  unfold testJet
  apply (one_grad _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (one_grad _ _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [Soft.input_norm o.g 0 X]

theorem mark_bound (X : Obs o.L) (b : Bool) :
    ‖mark o.g o.u o.Q X b‖ ≤ 16*(o.L:ℝ)^4*‖X‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : Cell o.L, ∑ _q : Cell o.L, 2*2*(4*‖X‖) := by
      refine Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul (mul_le_mul (blue_norm o.guard.per _ _) (blue_norm o.guard.per _ _)
        (norm_nonneg _) (by norm_num)) (o.raw_bound _ _ _ _) (norm_nonneg _) (by norm_num)
    _ = _ := by simp [Cell,ZMod.card,nsmul_eq_mul]; ring

theorem mark_sub (X Y : Obs o.L) (b : Bool) :
    ‖mark o.g o.u o.Q X b-mark o.g o.u o.Q Y b‖ ≤ 16*(o.L:ℝ)^4*‖X-Y‖ := by
  have he : mark o.g o.u o.Q (X-Y) b = mark o.g o.u o.Q X b-mark o.g o.u o.Q Y b := by
    simp only [mark,sectorRaw,testJet,Soft.input,compressAt,mul_sub,sub_mul,map_sub,mean_sub,
      Finset.sum_sub_distrib]
  rw [← he]; exact o.mark_bound _ _

end Orbit

end PlaneSpin
end Kitaev
