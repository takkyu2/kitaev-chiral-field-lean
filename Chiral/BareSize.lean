module

public import Chiral.BareInput

/-!
# Size and fourth-order mass shift for the spin parameters
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}

structure Range (Q : Input) (q : ℝ) : Prop where
  pos : 0 < Q.energy
  near : Around Q.axes
  upper : Q.q ≤ q
  tiny : q ≤ 1/100

def zCap := 1+4*massFee

theorem zCap_pos : 0 < zCap := by unfold zCap; linarith [massFee_nn]

namespace Range
variable (h : Range Q q)
include h

theorem small : (|Q.J|+magSize Q.h)/Q.energy ≤ q := (le_max_left _ _).trans h.upper

theorem weak : Weak Q.j Q.field q := by
  have hh : 0 ≤ magSize Q.h := by unfold magSize; positivity
  constructor
  · rw [Input.j,abs_div,abs_of_pos h.pos]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right hh) h.pos.le).trans h.small
  intro i
  rw [Input.field,Coupled.normalize,abs_div,abs_of_pos h.pos]
  exact (div_le_div_of_nonneg_right ((mag_axis _ i).trans
    (le_add_of_nonneg_left (abs_nonneg _))) h.pos.le).trans h.small

theorem nn : 0 ≤ q := h.weak.nn

theorem bare : |Q.k| ≤ q^3 := by
  rw [Input.k,abs_div,abs_of_pos h.pos]
  have hx : 0 ≤ |Q.κ|/Q.energy := div_nonneg (abs_nonneg _) h.pos.le
  have hh : (|Q.κ|/Q.energy)^((1:ℝ)/3) ≤ q := (le_max_right _ _).trans h.upper
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hh 3
  rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hx] at ht
  norm_num at ht
  exact ht

theorem move (i : Axis) : |Q.shifted i-Q.axes i| ≤ q := by
  rw [Input.shifted,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact h.weak.1

theorem cube : Cube Q.shifted := by
  intro i
  apply (abs_sub_le _ (Q.axes i) _).trans
  have he : |Q.axes i-1| ≤ 1/80 := (h.near i).le.trans (min_le_left _ _)
  linarith only [he,h.move i,h.tiny]

theorem den : 1/2 ≤ Q.den ∧ Q.den ≤ 2 := h.cube.side 2
theorem den_pos : 0 < Q.den := h.cube.pos 2
theorem physical_pos : 0 < Q.unit := Input.unit_pos h.pos h.den_pos

theorem divide (hx : |x| ≤ v) : |x/Q.den| ≤ 2*v := by
  rw [abs_div,abs_of_pos h.den_pos,div_le_iff₀ h.den_pos]
  linarith only [hx,mul_le_mul_of_nonneg_left h.den.1 ((abs_nonneg x).trans hx)]

theorem normalized : WeakField Q.model (2*q) := by
  refine ⟨h.cube.near 0,h.cube.near 1,⟨h.divide h.weak.1,fun i => h.divide (h.weak.2 i)⟩,
    (h.divide h.bare).trans ?_,by linarith only [h.tiny]⟩
  linarith only [pow_nonneg h.nn 3]

theorem z_bound : |Q.z| ≤ zCap*q^3 := by
  rw [Input.z,zCap,add_mul,one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add h.bare (mul_le_mul h.near.cube.coeff_bound h.weak.product
    (abs_nonneg _) (mul_nonneg (by norm_num) massFee_nn))

theorem fourth : |Q.den*Q.model.mass-Q.z| ≤ coeffLip*q^4 := by
  rw [Q.ref_formula h.den_pos,Input.z,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  have hh := mul_le_mul (h.cube.change h.near.cube h.move) h.weak.product
    (abs_nonneg _) (mul_nonneg coeffLip_pos.le h.nn)
  exact hh.trans_eq (by ring)

end Range

end WeakSpin
end Kitaev
