module

public import Chiral.FieldNorm

/-!
# A quadratic cost for any translated family of charged spin words
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

section Square
variable {d : Type} [Fintype d] [DecidableEq d] {A X : Op d}

theorem reject_bracket (h : Cross A X 1) : reject X * A + A * reject X = A := by
  have he : A * reject X = accept X * A := by
    simpa only [reject,sign₂_one,neg_one_smul,neg_neg] using cross_accept 1 (show Cross A (-X) 1 by
      rw [cross_one,mul_neg,neg_mul,cross_one.mp h])
  rw [he,add_comm,← add_mul,accept_add_reject,one_mul]

theorem charged_square (ha : Reflection A) (hw : Reflection X) (hc : Cross A X 1)
    (v : ℝ) :
    0 ≤ reject X + v • A + v^2 • (1:Op d) := by
  let B := reject X + v • A
  have hh : star B = B := by
    unfold B
    rw [star_add,show star (reject X) = reject X from hw.defect.isSelfAdjoint,
      star_smul,show star A = A from ha.herm,star_trivial]
  have he : B * B = reject X + v • A + v^2 • (1:Op d) := by
    unfold B
    rw [add_mul,mul_add,mul_add,hw.defect.isIdempotentElem.eq,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,ha.sq,smul_smul,← pow_two,← add_assoc,
      add_assoc (reject X) _ (_ • _),← smul_add,reject_bracket hc]
  have hu := star_mul_self_nonneg B
  rwa [hh,he] at hu

theorem charged_cost (ha : Reflection A) (hw : Reflection X) (hc : Cross A X 1)
    {t : ℝ} (ht : 0 < t) (v : ℝ) :
    0 ≤ t • reject X + v • A + (v^2/t) • (1:Op d) := by
  have he := smul_nonneg ht.le (charged_square ha hw hc (v/t))
  rwa [smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',
    show t * (v/t)^2 = v^2/t by field_simp] at he

end Square

def ChargedFamily (A : Cell L → Obs L) : Prop :=
  (∀ r, Reflection (A r)) ∧ ∃ p : Cell L, ∀ r, Cross (A r) (W (r+p)) 1

theorem family_cost {A : Cell L → Obs L} (ha : ChargedFamily A) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    0 ≤ t • F L + v • (∑ r, A r) + ((L:ℝ)^2 * (v^2/t)) • (1:Obs L) := by
  obtain ⟨hr,p,hp⟩ := ha
  have he := Finset.sum_nonneg (s := Finset.univ)
    (fun r _ => charged_cost (hr r) (W_reflect _) (hp r) ht v)
  have hu := Equiv.sum_comp (Equiv.addRight p) (fun r => reject (W r))
  simp only [Equiv.coe_addRight] at hu
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,
    hu,Finset.sum_const,Finset.card_univ] at he
  simpa only [F,Cell,Fintype.card_prod,ZMod.card,pow_two,Nat.cast_mul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul] using he

end Coupled
end Kitaev
