module

public import Chiral.Integration

/-!
# A local derivative bound controlled only by restricted two-point data
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Real Majorana

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X R : Op d} {P Q : Op n}

def swept (C D : n → Op d) (t : ℝ) (X : Op d) :=
  dress (flow (rotor C D) t) X

def diff (C : n → Op d) (X : Op d) (i : n) := C i * X - X * C i

def twice (C : n → Op d) (X : Op d) (i j : n) :=
  C j * diff C X i + diff C X i * C j

omit [Fintype n] [DecidableEq n] in
theorem Pair.diag (h : Pair C D) (X : Op d) (i : n) : twice C X i i = 0 := by
  rw [twice,diff,mul_sub,sub_mul,← mul_assoc (C i) (C i),mul_assoc X,
    (h.left i).sq,one_mul,mul_one,mul_assoc]
  abel

omit [Fintype n] [DecidableEq n] in
theorem Pair.exterior (h : Pair C D) {i j : n} (hj : Commute (C j) X) :
    twice C X i j = 0 := by
  by_cases he : i = j
  · subst j; exact h.diag _ _
  have hc := h.first j i (Ne.symm he)
  rw [twice,diff,mul_sub,sub_mul,← mul_assoc (C j) (C i),hc,neg_mul,
    ← mul_assoc (C j) X,hj.eq,mul_assoc X, hc,mul_neg,← mul_assoc X]
  noncomm_ring
  simp [hj.eq]

omit [Fintype n] [DecidableEq n] in
theorem Pair.odd (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i j : n) :
    D j * diff C X i + diff C X i * D j = 0 := by
  rw [diff,mul_sub,sub_mul,← mul_assoc (D j) (C i),h.swap.cross,neg_mul,
    ← mul_assoc (D j) X,(hx j).eq,mul_assoc X,h.swap.cross,mul_neg]
  noncomm_ring
  simp [(hx j).eq]

theorem push_left {W : Op d} (hw : W ∈ unitary (Op d)) (A X : Op d) :
    A * dress W X = dress W (dress (star W) A * X) := by
  rw [dress_mul hw,dress_cancel hw]

theorem push_right {W : Op d} (hw : W ∈ unitary (Op d)) (A X : Op d) :
    dress W X * A = dress W (X * dress (star W) A) := by
  rw [dress_mul hw,dress_cancel hw]

omit [DecidableEq n] in
theorem Pair.diff_C (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i : n) (t : ℝ) :
    C i * swept C D t X - swept C D t X * C i = cos t • swept C D t (diff C X i) := by
  have hw := flow_unit h.skew t
  rw [swept,push_left hw,push_right hw,← dress_sub,h.flow_C,add_mul,mul_add,add_sub_add_comm,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,(hx i).eq,sub_self,add_zero,
    ← smul_sub,dress_smul]
  rfl

omit [DecidableEq n] in
theorem Pair.diff_D (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i : n) (t : ℝ) :
    D i * swept C D t X - swept C D t X * D i = (-sin t) • swept C D t (diff C X i) := by
  have hw := flow_unit h.skew t
  rw [swept,push_left hw,push_right hw,← dress_sub,h.flow_D,sub_mul,mul_sub,sub_sub_sub_comm,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,(hx i).eq,sub_self,zero_sub,
    ← smul_sub,← neg_smul,dress_smul]
  rfl

omit [DecidableEq n] in
theorem Pair.second_C (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i j : n) (t : ℝ) :
    C j * swept C D t (diff C X i) + swept C D t (diff C X i) * C j =
      cos t • swept C D t (twice C X i j) := by
  have hw := flow_unit h.skew t
  rw [swept,push_left hw,push_right hw,← dress_add,h.flow_C,add_mul,mul_add,add_add_add_comm]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_add,h.odd hx,
    smul_zero,add_zero,dress_smul,twice,swept]

omit [DecidableEq n] in
theorem Pair.second_D (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i j : n) (t : ℝ) :
    D j * swept C D t (diff C X i) + swept C D t (diff C X i) * D j =
      (-sin t) • swept C D t (twice C X i j) := by
  have hw := flow_unit h.skew t
  rw [swept,push_left hw,push_right hw,← dress_add,h.flow_D,sub_mul,mul_sub,sub_add_sub_comm]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_add,h.odd hx,smul_zero,zero_sub,
    ← neg_smul,dress_smul,twice,swept]

omit [DecidableEq n] in
theorem Pair.free (h : Pair C D) (hx : ∀ j, Commute (D j) X) (i : n) (t : ℝ) :
    C i * D i * swept C D t X - swept C D t X * (C i * D i) =
      (-sin t) • (C i * swept C D t (diff C X i)) +
      cos t • (swept C D t (diff C X i) * D i) := by
  rw [← Matrix.mul_smul,← Matrix.smul_mul,← h.diff_D hx,← h.diff_C hx]
  noncomm_ring

theorem Pair.identity (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (i : n) (t : ℝ) :
    mean R (C i * D i * swept C D t X - swept C D t X * (C i * D i)) =
      ∑ j, ((-sin t * cos t:ℝ):ℂ) * (P i j-Q i j) * mean R (swept C D t (twice C X i j)) := by
  rw [h.free hx,mean_add,mean_real,mean_real,hc.forward hp h.left hr,
    hd.backward hq h.right hr,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.second_C hx,h.second_D hx,mean_real,mean_real,Matrix.sub_apply,Matrix.one_apply,
    Complex.ofReal_mul]
  split
  next he =>
    subst j
    simp [h.diag,swept,dress,mean]
  ring

end Swap
end Kitaev
