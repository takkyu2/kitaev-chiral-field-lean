module

public import Chiral.VacuumFibre
public import Chiral.Nuclear

/-!
# A dimension-independent bound by factored graded differences
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {a b t : ℝ}

theorem conjugate_diff (hy : star Y = -Y) (ht : 0 ≤ t) (X : Op d) :
    ‖X - dress (flow Y t) X‖ ≤ t * ‖Y * X - X * Y‖ := by
  have hd (u : ℝ) : HasDerivAt (fun s => dress (flow Y s) X)
      (dress (flow Y u) (Y * X - X * Y)) u := by
    have he := ((hasDerivAt_exp_smul_const Y u).mul_const X).mul
      (hasDerivAt_exp_smul_const Y u).star
    convert he using 1 <;> try rfl
    simp only [dress,flow,star_mul,hy]
    noncomm_ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => dress (flow Y s) X) (a := 0) (b := t)
    (f' := fun s => dress (flow Y s) (Y * X - X * Y))
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => (norm_dress (flow_unit hy s) (Y*X-X*Y)).le)
    _ (Set.right_mem_Icc.mpr ht)
  rwa [flow_zero,show dress (1:Op d) X = X by simp [dress],sub_zero,mul_comm,norm_sub_rev] at hh

theorem Fibre.displacement (h : Fibre C J Z F) (hz : Z * X * Z = X) :
    ‖X - mean F X • Z‖ ≤ Real.pi/2 *
      ‖rotor (first C) (second C J) * left X - left X * rotor (first C) (second C J)‖ := by
  let Y := dress (turn C J) (left X)
  have he : Z * slice F (left X - Y) * Z = X - mean F X • Z := by
    rw [map_sub,slice_left h.atom,mul_sub,sub_mul,hz]
    exact congrArg (X - ·) (h.endpoint X)
  rw [← he]
  exact (compress_norm h.proj _).trans ((slice_norm h.atom _).trans
    (conjugate_diff h.pair.skew (by positivity) _))

omit [Fintype n] [DecidableEq n] in
theorem second_cross (hx : Cross J X e) (C : n → Op d) (i : n) :
    Cross (second C J i) (left X) e := by
  rw [Cross,second,left_app,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,
    show J*X = _ from hx,smul_kronecker]

omit [Fintype n] [DecidableEq n] in
theorem rotor_single (hx : Cross J X e) (C : n → Op d) (i : n) :
    first C i * second C J i * left X - left X * (first C i * second C J i) =
      sign₂ e • (left (grad (C i) e X) * second C J i) := by
  have he := second_cross hx C i
  unfold Cross at he
  rw [mul_assoc,he,Matrix.mul_smul,← mul_assoc,← mul_assoc,grad_def,map_sub,map_smul,
    map_mul,map_mul,sub_mul,Matrix.smul_mul,smul_sub,smul_smul,sign₂_sq,one_smul]
  rfl

theorem rotor_cost [Nonempty d] (hg : Graded C J) (hx : Cross J X e)
    (hb : Nuclear B b) (ha : 0 ≤ a) {f : n → Op d}
    (hf : ∀ v, ‖evalRow f v‖ ≤ a * length v)
    (he : ∀ i, grad (C i) e X = row f B i) :
    ‖rotor (first C) (second C J) * left X - left X * rotor (first C) (second C J)‖ ≤ b*a := by
  let g := fun i => left (f i)
  have hv (v : n → ℂ) : ‖evalRow g v‖ ≤ a * length v := by
    have hh : evalRow g v = left (evalRow f v) := by simp only [evalRow,map_sum,map_smul,g]
    rw [hh]
    exact (NonUnitalStarAlgHom.norm_apply_le left (evalRow f v)).trans (hf v)
  have hr (i : n) : left (row f B i) = row g B i := by simp only [Majorana.row,map_sum,map_smul,g]
  rw [rotor,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib]
  simp only [rotor_single hx,he,hr,← Finset.smul_sum]
  rw [norm_smul,norm_smul,unit_sign,one_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have hd : Legs (second C J) := pair_legs hg.tensor.swap
  exact (mul_le_mul_of_nonneg_left (hb.pairing_le hd ha hv)
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

theorem Fibre.oscillation [Nonempty d] (h : Fibre C J Z F) (hx : Cross J X e)
    (hz : Z * X * Z = X) (hb : Nuclear B b) (ha : 0 ≤ a) {f : n → Op d}
    (hf : ∀ v, ‖evalRow f v‖ ≤ a * length v)
    (he : ∀ i, grad (C i) e X = row f B i) :
    ‖X - mean F X • Z‖ ≤ 2*b*a := by
  apply (h.displacement hz).trans
  rw [mul_assoc]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) (rotor_cost h.gen hx hb ha hf he)
    (norm_nonneg _) (by norm_num)

end Soft
end Kitaev
