module

public import Chiral.EvenSupport

/-!
# A commutator bound proportional only to the number of observed Majoranas
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

variable {a : ℝ}

omit [Fintype n] [DecidableEq n] [DecidableEq d] in
theorem EvenOp.mul (h : EvenOp C D Y) (h' : EvenOp C D W) : EvenOp C D (Y*W) :=
  fun X e hc hd => (h X e hc hd).mul_left (h' X e hc hd)

omit [Fintype n] [DecidableEq n] in
theorem EvenOp.exp (h : EvenOp C D Y) (t : ℝ) : EvenOp C D (flow Y t) :=
  fun X e hc hd => ((h X e hc hd).smul_left t).exp_left

def pinch (J Y : Op d) := (2:ℝ)⁻¹ • (Y + J*Y*J)

omit [Fintype n] [DecidableEq n] in
theorem EvenOp.pinchAt (h : EvenOp C D Y) (i : n) : EvenOp C D (pinch (C i) Y) := by
  intro X e hc hd
  have hh := h X e hc hd
  have he := ((hc i).mul_left_comm hh).mul_left (hc i)
  rw [bit_pair,cross_zero] at he
  exact (hh.add_left he).smul_left _

omit [Fintype n] in
theorem pinch_comm (h : Pair C D) (j i : n) (hv : j ≠ i → Commute Y (C j)) :
    Commute (pinch (C i) Y) (C j) := by
  by_cases hj : j = i
  · subst j
    have hh := split_same (h.left i) Y 0
    simp only [cross_zero,splitAt,sign₂_zero,one_smul] at hh
    exact hh.symm.smul_left _
  have hh := hv hj
  have he := cross_one.mpr (h.first i j (Ne.symm hj))
  have ht := (he.mul_left_comm hh).mul_left he
  rw [bit_pair,cross_zero] at ht
  exact (hh.add_left ht).smul_left _

theorem pinch_dist (h : Reflection J) (Y W : Op d) :
    ‖Y - pinch J W‖ ≤ ‖Y-W‖ + ‖Y*J-J*Y‖ / 2 := by
  have he : Y - pinch J W = (2:ℝ)⁻¹ •
      ((Y-W)+dress J (Y-W)+(Y*J-J*Y)*J) := by
    rw [pinch,dress,h.herm.star_eq,sub_mul,mul_sub,sub_mul,mul_assoc Y J,h.sq,mul_one]
    module
  have ht : ‖(Y*J-J*Y)*J‖ = ‖Y*J-J*Y‖ :=
    CStarRing.norm_mul_coe_unitary _ ⟨_,h.unit⟩
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq
  rw [ht,norm_dress h.unit]
  ring

omit [Fintype n] in
theorem EvenOp.pinch_set (h : Pair C D) (hy : EvenOp C D Y)
    (ha : ∀ i ∈ I, ‖Y*C i-C i*Y‖ ≤ a) :
    ∃ W, EvenOp C D W ∧ (∀ j ∈ I, Commute W (C j)) ∧ ‖Y-W‖ ≤ I.card*a/2 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨Y,hy,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨W,hw,hc,hb⟩ := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    refine ⟨_,hw.pinchAt i,fun j hj => pinch_comm h j i fun hn =>
      hc j ((Finset.mem_insert.mp hj).resolve_left hn),?_⟩
    apply (pinch_dist (h.left i) _ _).trans
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ]
    linarith only [hb,ha i (Finset.mem_insert_self _ _)]

omit [Fintype n] in
theorem EvenOp.local_comm (h : Pair C D) (hy : EvenOp C D Y)
    (ha : ∀ i ∈ I, ‖Y*C i-C i*Y‖ ≤ a) (hx : Piece C D I 0 X) :
    ‖Y*X-X*Y‖ ≤ I.card*a*‖X‖ := by
  obtain ⟨W,hw,hc,hb⟩ := hy.pinch_set h ha
  have he : Y*X-X*Y = (Y-W)*X-X*(Y-W) := by rw [sub_mul,mul_sub,(hw.outside h hc hx).eq]; abel
  rw [he]
  apply ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg X)]

omit [Fintype n] in
theorem compare_even (h : Pair C D) (hv : V ∈ unitary (Op d)) (hw : W ∈ unitary (Op d))
    (hy : EvenOp C D (star W*V))
    (ha : ∀ i ∈ I, ‖dress V (C i)-dress W (C i)‖ ≤ a) (hx : Piece C D I 0 X) :
    ‖dress V X - dress W X‖ ≤ I.card*a*‖X‖ := by
  have he (A : Op d) :
      ‖dress V A - dress W A‖ = ‖star W*V*A - A*(star W*V)‖ := by
    rw [← CStarRing.norm_coe_unitary_mul ⟨_,star_unit hw⟩ (dress V A - dress W A),
      ← CStarRing.norm_mul_coe_unitary _ ⟨_,hv⟩]
    change ‖star W*(dress V A-dress W A)*V‖ = _
    rw [mul_sub,sub_mul,dress,dress,← mul_assoc (star W) (W*A),← mul_assoc (star W) W,
      hw.1,one_mul,mul_assoc (star W) (V*A*star V),mul_assoc _ (star V) V,hv.1,mul_one]
    simp only [mul_assoc]
  rw [he]
  exact hy.local_comm h (fun i hi => (he _).symm.le.trans (ha i hi)) hx

end Shell
end Kitaev
