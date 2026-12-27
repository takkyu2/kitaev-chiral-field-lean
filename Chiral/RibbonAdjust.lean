module

public import Chiral.RibbonAction

/-!
# An operator-norm correction to exact band preservation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

variable {M : M3} {c : Triad d}

/-- Leave the block off the low band unchanged. -/
def correct (P X Y : Op d) := (1-P)*X*(1-P) + Y

theorem correct_band (hp : IsStarProjection P) (hy : Y * P = Y) (X : Op d) :
    correct P X Y * P = Y := by
  rw [correct,add_mul,mul_assoc _ (1-P),sub_mul 1 P P,one_mul,hp.isIdempotentElem.eq,
    sub_self,mul_zero,zero_add,hy]

theorem correct_star (hp : IsStarProjection P) (hx : star X = X) (hy : star Y = Y) :
    star (correct P X Y) = correct P X Y := by
  simp only [correct,star_add,star_mul,star_sub,star_one,hp.isSelfAdjoint.star_eq,
    hx,hy,mul_assoc]

theorem correct_cost (hp : IsStarProjection P) (hx : star X = X) (hy : star Y = Y)
    (hl : P * Y = Y) (hr : Y * P = Y) (hb : ‖(X-Y)*P‖ ≤ ε) :
    ‖correct P X Y - X‖ ≤ 2*ε := by
  have ht : X-correct P X Y = (X-Y)*P + star ((X-Y)*P)*(1-P) := by
    rw [star_mul,star_sub,hx,hy,hp.isSelfAdjoint.star_eq,sub_mul,hr,mul_sub P X,hl,
      correct,sub_mul,one_mul]
    simp only [mul_sub,sub_mul,mul_one,hr]
    abel
  rw [norm_sub_rev,ht,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add hb
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ hp.one_sub)).trans hb

/-- A supported approximation and an exactly band-preserving operator. -/
structure Realizes (P X Y A : Op d) (δ : ℝ) : Prop where
  sa : Y.IsHermitian
  acts : Y * P = A
  cost : ‖Y-X‖ ≤ δ

theorem Basis3.realize (h : Basis3 P c) (hp : IsStarProjection P)
    (hx : X.IsHermitian) (hm : star M = M) (hb : ‖(X-logical c M)*P‖ ≤ ε) :
    Realizes P X (correct P X (logical c M)) (logical c M) (2*ε) := by
  have hy : star (logical c M) = logical c M := by rw [logical_star,hm]
  exact ⟨correct_star hp hx hy,correct_band hp (h.right M) X,
    correct_cost hp hx hy (h.left M) (h.right M) hb⟩

end Ribbon
end Kitaev
