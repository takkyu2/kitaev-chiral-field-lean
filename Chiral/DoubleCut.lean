module

public import Chiral.ShellPrice

/-!
# Two-sided form bounds from discarded columns
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {P Q X Y A B : Op d} {a b : ℝ}

def Bounds (X A : Op d) := X ≤ A ∧ -X ≤ A

namespace Bounds

omit [Fintype d] [DecidableEq d] in
theorem mono (h : Bounds X A) (hn : A ≤ B) : Bounds X B :=
  ⟨h.1.trans hn,h.2.trans hn⟩

omit [Fintype d] [DecidableEq d] in
theorem add (h : Bounds X A) (k : Bounds Y B) : Bounds (X+Y) (A+B) :=
  ⟨add_le_add h.1 k.1,by rw [neg_add]; exact add_le_add h.2 k.2⟩

omit [Fintype d] [DecidableEq d] in
theorem sum {V W : ι → Op d} (hv : ∀ i, Bounds (V i) (W i)) :
    Bounds (∑ i, V i) (∑ i, W i) := by
  refine ⟨Finset.sum_le_sum fun i _ => (hv i).1,?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => (hv i).2

theorem of_norm (hx : X.IsHermitian) (hn : ‖X‖ ≤ a) : Bounds X (a • (1:Op d)) :=
  ⟨order_of_norm hx hn,order_of_norm hx.neg (by rw [norm_neg]; exact hn)⟩

theorem of_support (hp : IsStarProjection P) (hx : X.IsHermitian)
    (hz : P*X = X) (hn : ‖X‖ ≤ a) : Bounds X (a • P) := by
  have he := congrArg star hz
  rw [star_mul,show star X = X from hx,hp.isSelfAdjoint.star_eq] at he
  have hh := isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint
  have hu := compress_mono (of_norm hx hn).1 hh
  have hv := compress_mono (of_norm hx hn).2 hh
  rw [hz,he,compress_scalar hp] at hu
  rw [mul_neg,neg_mul,hz,he,compress_scalar hp] at hv
  exact ⟨hu,hv⟩

omit [Fintype d] [DecidableEq d] in
theorem plus {a b : ℝ} (h : Bounds X (a • A)) (k : Bounds Y (b • A)) :
    Bounds (X+Y) ((a+b) • A) := by
  rw [add_smul]; exact h.add k

end Bounds

def clip (P X : Op d) := P*X*P

omit [DecidableEq d] in
theorem herm_clip (hp : IsStarProjection P) (hx : X.IsHermitian) : (clip P X).IsHermitian := by
  change star _ = _
  rw [clip,star_mul,star_mul,show star X = X from hx,hp.isSelfAdjoint.star_eq,mul_assoc]

theorem clip_error (hp : IsStarProjection P) (hx : X.IsHermitian) :
    ‖X-clip P X‖ ≤ 2*‖X*(1-P)‖ := by
  have he : X-clip P X = (1-P)*X + P*(X*(1-P)) := by unfold clip; noncomm_ring
  have hh : ‖(1-P)*X‖ = ‖X*(1-P)‖ := by
    rw [← norm_star,star_mul,show star X = X from hx,hp.one_sub.isSelfAdjoint.star_eq]
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add hh.le ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (Swap.proj_norm hp) (norm_nonneg _)).trans_eq (one_mul _)))

theorem diff_clip (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hh : Q*P = P) (hx : X.IsHermitian) (ha : ‖X*(1-P)‖ ≤ a) (hb : ‖X*(1-Q)‖ ≤ b) :
    Bounds (clip Q X-clip P X) ((2*a+2*b) • Q) := by
  apply Bounds.of_support hq ((herm_clip hq hx).sub (herm_clip hp hx))
  · rw [clip,clip,mul_sub,← mul_assoc,← mul_assoc,hq.isIdempotentElem.eq,
      ← mul_assoc Q,← mul_assoc Q,hh]
  have he := norm_sub_le_norm_sub_add_norm_sub (clip Q X) X (clip P X)
  rw [norm_sub_rev (clip Q X) X] at he
  rw [add_comm (2*a)]
  exact he.trans (add_le_add ((clip_error hq hx).trans (by gcongr))
    ((clip_error hp hx).trans (by gcongr)))

end Shell
end Kitaev
