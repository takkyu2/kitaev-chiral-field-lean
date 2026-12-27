module

public import Chiral.Confinement

/-!
# A reduced real resolvent on the microscopic spin space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

section Matrix
variable {d : Type} [Fintype d] [DecidableEq d] {A P U : Op d} {b : ℝ}

theorem inverse_control (hb : 0 < b) (h : b • (1:Op d) ≤ A) :
    A.PosDef ∧ ‖A⁻¹‖ ≤ b⁻¹ := by
  have hd : A.PosDef := by
    have hu := (PosDef.one.smul hb).add_posSemidef (Matrix.le_iff.mp h)
    rwa [add_sub_cancel] at hu
  refine ⟨hd,?_⟩
  have hc := compress_mono h hd.inv.isHermitian
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hd.isUnit),
    one_mul] at hc
  have ht := CStarAlgebra.norm_le_norm_of_le_of_nonneg hc
    (smul_nonneg hb.le (show 0 ≤ A⁻¹ * A⁻¹ by
      simpa only [star_eq_conjTranspose,hd.inv.isHermitian.eq] using star_mul_self_nonneg A⁻¹))
  have he := CStarRing.norm_star_mul_self (x := A⁻¹)
  rw [star_eq_conjTranspose,hd.inv.isHermitian.eq] at he
  rw [norm_smul,Real.norm_of_nonneg hb.le,he,← mul_assoc] at ht
  rcases (norm_nonneg A⁻¹).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  rw [← one_div b,le_div_iff₀ hb,mul_comm]
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using ht) hz

def padding (P A : Op d) (b : ℝ) := A * (1-P) + b • P
def reduced (P A : Op d) (b : ℝ) := (1-P) * (padding P A b)⁻¹ * (1-P)

theorem padding_le (h : b • (1-P) ≤ A * (1-P)) : b • (1:Op d) ≤ padding P A b := by
  simpa only [padding,smul_sub,sub_add_cancel] using add_le_add_left h (b • P)

theorem reduced_le (hp : IsStarProjection P) (hb : 0 < b) (h : b • (1-P) ≤ A * (1-P)) :
    ‖reduced P A b‖ ≤ b⁻¹ :=
  (compress_norm hp.one_sub _).trans (inverse_control hb (padding_le h)).2

theorem reduced_nonneg (hp : IsStarProjection P) (hb : 0 < b) (h : b • (1-P) ≤ A * (1-P)) :
    0 ≤ reduced P A b := by
  have he := compress_mono (nonneg_iff_posSemidef.mpr
    (inverse_control hb (padding_le h)).1.inv.posSemidef)
    (isHermitian_iff_isSelfAdjoint.mpr hp.one_sub.isSelfAdjoint)
  simpa only [reduced,mul_zero,zero_mul] using he

theorem reduced_comm (hc : Commute U A) (hd : Commute U P)
    (hb : 0 < b) (h : b • (1-P) ≤ A * (1-P)) : Commute U (reduced P A b) := by
  have hu := (inverse_control hb (padding_le h)).1.isUnit
  have hq := (Commute.one_right _).sub_right hd
  have hm : Commute U (padding P A b) := (hc.mul_right hq).add_right (hd.smul_right _)
  have hi : Commute U (padding P A b)⁻¹ := inv_transport hu hu hm.eq
  exact (hq.mul_right hi).mul_right hq

theorem reduced_kill (hp : IsStarProjection P) (A : Op d) (b : ℝ) : reduced P A b * P = 0 := by
  rw [reduced,mul_assoc,sub_mul 1 P P,one_mul,hp.isIdempotentElem.eq,sub_self,mul_zero]

theorem kill_reduced (hp : IsStarProjection P) (A : Op d) (b : ℝ) : P * reduced P A b = 0 := by
  rw [reduced,← mul_assoc,← mul_assoc,mul_sub P 1 P,mul_one,hp.isIdempotentElem.eq,sub_self,zero_mul,zero_mul]

theorem reduced_left (hp : IsStarProjection P) (hc : Commute A P)
    (hb : 0 < b) (h : b • (1-P) ≤ A * (1-P)) : A * reduced P A b = 1-P := by
  have hu := (inverse_control hb (padding_le h)).1.isUnit
  have he : A * (1-P) = (1-P) * padding P A b := by
    rw [padding,mul_add,← mul_assoc,((Commute.one_right _).sub_right hc).symm.eq,mul_assoc,
      hp.one_sub.isIdempotentElem.eq,Matrix.mul_smul,sub_mul,one_mul,hp.isIdempotentElem.eq,
      sub_self,smul_zero,add_zero]
  rw [reduced,← mul_assoc,← mul_assoc,he,mul_assoc (1-P) (padding _ _ _),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),mul_one,hp.one_sub.isIdempotentElem.eq]

theorem reduced_right (hp : IsStarProjection P) (hc : Commute A P)
    (hb : 0 < b) (h : b • (1-P) ≤ A * (1-P)) : reduced P A b * A = 1-P := by
  rw [← (reduced_comm (Commute.refl A) hc hb h).eq,reduced_left hp hc hb h]

end Matrix
end Coupled
end Kitaev
