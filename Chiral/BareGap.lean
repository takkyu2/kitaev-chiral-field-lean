module

public import Chiral.BareMotion

/-!
# Fourth-order comparison of the solvable gap and the bare leading mass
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

namespace Range
variable (h : Range Q q)
include h

theorem leading_bound :
    4*|Q.z| ≤ Q.leadingMass ∧ Q.leadingMass ≤ 12*|Q.z| := by
  have hn := h.near.cube.node
  unfold Input.leadingMass
  constructor
  · exact le_mul_of_one_le_right (by positivity) hn.1
  exact (mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ 4*|Q.z| by positivity)).trans_eq (by ring)

theorem ref_error (ht : Tiny q) :
    |Q.den*leading Q.model.ax Q.model.ay Q.model.mass-Q.leadingMass| ≤
      (12*coeffLip+4*zCap*nodeCap)*q^4 := by
  let R := Bloch.strength Q.model.ax Q.model.ay
  have hr : 1 ≤ R ∧ R ≤ 3 := strength_bounds (h.shift_node ht).1 (h.shift_node ht).2
  have h₁ := (abs_abs_sub_abs_le_abs_sub (Q.den*Q.model.mass) Q.z).trans h.fourth
  have h₂ := mul_le_mul h₁ hr.2 (by linarith [hr.1] : 0 ≤ R) (mul_nonneg coeffLip_pos.le (by positivity))
  have h₃ := mul_le_mul h.z_bound (h.node_error ht) (abs_nonneg _)
    (mul_nonneg zCap_pos.le (pow_nonneg h.nn _))
  have he : Q.den*leading Q.model.ax Q.model.ay Q.model.mass-Q.leadingMass =
      4*((|Q.den*Q.model.mass|-|Q.z|)*R+|Q.z| * (R-nodeFactor Q.axes)) := by
    rw [abs_mul,abs_of_pos h.den_pos]
    unfold R leading Input.leadingMass
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hh := abs_add_le ((|Q.den*Q.model.mass|-|Q.z|)*R) (|Q.z| * (R-nodeFactor Q.axes))
  rw [abs_mul _ R,abs_of_pos (by linarith [hr.1] : 0 < R),abs_mul |Q.z|,abs_abs] at hh
  change |Q.z| * |R-nodeFactor Q.axes| ≤ _ at h₃
  linarith only [h₂,h₃,hh]

theorem gap_error (ht : Tiny q) :
    |Q.predicted-Q.leadingMass| ≤ gapCap*q^4 := by
  apply (abs_sub_le _ (Q.den*leading Q.model.ax Q.model.ay Q.model.mass) _).trans
  apply (add_le_add (h.cone_error ht) (h.ref_error ht)).trans_eq
  unfold gapCap
  ring

theorem leading_pos (hz : 0 < |Q.z|) : 0 < Q.leadingMass :=
  (mul_pos (by norm_num) hz).trans_le h.leading_bound.1

theorem M_pos (hz : 0 < |Q.z|) : 0 < Q.M := mul_pos h.pos (h.leading_pos hz)

theorem predictions (hz : 0 < |Q.z|) (he : |Q.predicted-Q.leadingMass| ≤ |Q.z|) :
    |Q.z| ≤ Q.refGap ∧ 3/4*Q.leadingMass ≤ Q.predicted ∧ Q.predicted ≤ 2*Q.leadingMass := by
  have hl := h.leading_bound.1
  have hh := abs_le.mp he
  refine ⟨?_,by linarith,by linarith⟩
  apply le_of_mul_le_mul_left _ h.den_pos
  change Q.den * |Q.z| ≤ Q.predicted
  linarith only [hh,hl,mul_le_mul_of_nonneg_right h.den.2 hz.le,hz]

theorem sign (hz : 0 < |Q.z|) (hm : |Q.den*Q.model.mass-Q.z| ≤ |Q.z|/2) :
    0 < Q.model.mass * Q.z := by
  rcases (abs_pos.mp hz).lt_or_gt with h₁|h₁
  · rw [abs_of_neg h₁] at hm
    have h₂ : Q.den*Q.model.mass < 0 := by linarith only [(abs_le.mp hm).2,h₁]
    exact mul_pos_of_neg_of_neg (neg_of_mul_neg_right h₂ h.den_pos.le) h₁
  rw [abs_of_pos h₁] at hm
  have h₂ : 0 < Q.den*Q.model.mass := by linarith only [(abs_le.mp hm).1,h₁]
  exact mul_pos (pos_of_mul_pos_right h₂ h.den_pos.le) h₁

end Range

end WeakSpin
end Kitaev
