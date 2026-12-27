module

public import Chiral.PolarLeg

/-!
# Canonical anticommutation relations including both missing frequencies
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

theorem polar_adj (hu : Legs U) (hf : Silent i f) (a : Axis)
    {k l : Cell L} (hk : amplitude k ≠ 0) (hl : amplitude l ≠ 0) :
    anti (star (polarLeg U f i a k)) (polarLeg U f i a l) = if k = l then 1 else 0 := by
  have h := fun b c => adj_pair hu hf a b c hk hl
  rw [polarLeg,polarLeg,star_smul,star_sub,star_smul,anti_scale,anti_scale',anti_sub,
    anti_scale,anti_sub',anti_sub',anti_scale',anti_scale',h,h,h,h]
  by_cases he : k = l
  · subst l
    have ht : star (Complex.I*unitPhase k)*(Complex.I*unitPhase k) = 1 := by
      rw [star_mul,show star Complex.I = -Complex.I by simp,← mul_assoc, mul_assoc
        (star (unitPhase k)),neg_mul,Complex.I_mul_I,neg_neg,mul_one,unit_cancel hk]
    simp only [and_true,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,smul_zero,
      sub_zero,zero_sub,smul_neg,sub_neg_eq_add,smul_smul,ht,one_smul,star_inv₀,star_ofNat]
    rw [show (2:Op d) = (2:ℂ) • (1:Op d) by rw [two_smul,one_add_one_eq_two],
      ← add_smul,smul_smul]
    norm_num
  simp [he]

theorem polar_zero (hu : Legs U) (hf : Silent i f) (a : Axis)
    {k l : Cell L} (hk : amplitude k ≠ 0) (hl : amplitude l ≠ 0) :
    anti (polarLeg U f i a k) (polarLeg U f i a l) = 0 := by
  have h := fun b c => plain_pair hu hf a b c hk hl
  rw [polarLeg,polarLeg,anti_scale,anti_scale',anti_sub,anti_scale,anti_sub',anti_sub',
    anti_scale',anti_scale',h,h,h,h]
  by_cases he : -k = l
  · subst l
    have ht : (Complex.I*unitPhase k)*(Complex.I*unitPhase (-k)) = -1 := by
      rw [unit_neg,mul_mul_mul_comm,Complex.I_mul_I,mul_comm (unitPhase k),unit_cancel hk,mul_one]
    simp only [and_true,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,smul_zero,
      sub_zero,zero_sub,smul_neg,sub_neg_eq_add,smul_smul,ht,neg_smul,one_smul,add_neg_cancel]
  simp [he]

theorem create_car (hu : Legs U) (hf : Silent i f) (a : Axis) (k l : Cell L) :
    anti (star (create U f i a k)) (create U f i a l) =
      if k = l ∧ amplitude k ≠ 0 then 1 else 0 := by
  by_cases hk : amplitude k = 0
  · simp [create,hk,anti]
  by_cases hl : amplitude l = 0
  · have he : k ≠ l := by rintro rfl; contradiction
    simp [create,he,hl,anti]
  simp [create,hk,hl,polar_adj hu hf a hk hl]

theorem create_zero (hu : Legs U) (hf : Silent i f) (a : Axis) (k l : Cell L) :
    anti (create U f i a k) (create U f i a l) = 0 := by
  by_cases hk : amplitude k = 0
  · simp [create,hk,anti]
  by_cases hl : amplitude l = 0
  · simp [create,hl,anti]
  simp [create,hk,hl,polar_zero hu hf a hk hl]

end Bath

end Defect
end Kitaev
