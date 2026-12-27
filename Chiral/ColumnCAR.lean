module

public import Chiral.ColumnStrict
public import Chiral.ColumnMap

/-!
# Signed mode insertions and removals on the physical vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

namespace Col

variable {ch : Bool → Chain}

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

theorem diagonal (h : Moving ch T R P D) (i : ℕ) : D i * D i = 0 := by
  have he := h.skew i i
  rw [anti,← two_smul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem create_at (h : Moving ch T R P D) (i : ℕ) (x : Col) :
    realize D (push i x) = D i * realize D x := by
  induction x with
  | v a => simp [push,realize]
  | br j l r il ir =>
    rw [push]
    split
    · rw [realize,leaf_zero,zero_add]
    split
    next hij =>
      subst j
      rw [realize,leaf_zero,zero_add,realize,mul_add,← mul_assoc,diagonal h,zero_mul,add_zero]
    have hh := eq_neg_of_add_eq_zero_left (h.skew i j)
    rw [realize,realize,realize_times,il,ir,Int.cast_neg,Int.cast_one,neg_smul,one_smul,mul_neg,
      mul_add,← mul_assoc (D i),hh,neg_mul,mul_assoc]

theorem swap (h : Moving ch T R P D) (hi : i < 30) (hj : j < 30) (hne : i ≠ j) :
    star (D i) * D j = -(D j * star (D i)) :=
  eq_neg_of_add_eq_zero_left ((h.mixed _ hi _ hj).trans (ite_eq_right hne))

theorem erase_before (h : Moving ch T R P D) (hi : i < n) (h30 : i < 30)
    (hx : valid n x = true) : star (D i) * (realize D x * R) = 0 := by
  induction x generalizing n with
  | v a =>
    rw [realize,Matrix.smul_mul,one_mul,Matrix.mul_smul,h.vacuum,smul_zero]
  | br j l r il ir =>
    rw [good_br] at hx
    rw [realize,add_mul,mul_add,il (by omega) hx.2.2.1,mul_assoc,← mul_assoc (star _),
      swap h h30 hx.2.1 (by omega),neg_mul,mul_assoc,ir (by omega) hx.2.2.2,mul_zero,neg_zero,zero_add]

theorem erase_first (h : Moving ch T R P D) (hi : i < 30) (hx : valid (i+1) x = true) :
    star (D i) * (D i * (realize D x * R)) = realize D x * R := by
  have hs := h.mixed i hi i hi
  rw [anti,ite_eq_left rfl] at hs
  rw [← mul_assoc,eq_sub_of_add_eq hs,sub_mul,one_mul,mul_assoc,
      erase_before h (Nat.lt_succ_self i) hi hx,mul_zero,sub_zero]

theorem destroy_at (h : Moving ch T R P D) (hi : i < 30) (hx : valid n x = true) :
    realize D (pull i x) * R = star (D i) * (realize D x * R) := by
  induction x generalizing n with
  | v a =>
    rw [pull,leaf_zero,zero_mul,realize,Matrix.smul_mul,one_mul,Matrix.mul_smul,h.vacuum,smul_zero]
  | br j l r il ir =>
    rw [good_br] at hx
    rw [pull]
    split
    next hij =>
      rw [leaf_zero,zero_mul]
      exact (erase_before h hij hi (good_br.mpr ⟨le_rfl,hx.2⟩)).symm
    split
    next hij =>
      subst j
      rw [realize,add_mul,mul_add,erase_before h (Nat.lt_succ_self i) hi hx.2.2.1,
        mul_assoc,erase_first h hi hx.2.2.2,zero_add]
    rw [realize,realize,add_mul,add_mul,mul_assoc,mul_assoc,il hx.2.2.1,realize_times,
      Int.cast_neg,Int.cast_one,neg_smul,one_smul,neg_mul,ir hx.2.2.2,mul_neg,mul_add,
      ← mul_assoc (star (D i)) (D j),swap h hi hx.2.1 (by omega),neg_mul,mul_assoc]

end Col

end Bath

end Defect
end Kitaev
