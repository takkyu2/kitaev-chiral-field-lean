module

public import Chiral.TwoGap

/-!
# Spectral restriction by a conserved spin projector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B P Q Z : Op d}

/-- The outside spectrum is fixed at two. -/
def clamp (Z A : Op d) := A * Z + (2:ℝ) • (1-Z)

theorem clamp_right (hz : IsStarProjection Z) (A : Op d) : clamp Z A * Z = A * Z := by
  rw [clamp,add_mul,mul_assoc,hz.isIdempotentElem.eq,Matrix.smul_mul,sub_mul,one_mul,
    hz.isIdempotentElem.eq,sub_self,smul_zero,add_zero]

theorem clamp_left (hz : IsStarProjection Z) (hc : Commute A Z) : Z * clamp Z A = A * Z := by
  rw [clamp,mul_add,← mul_assoc,← hc.eq,mul_assoc,hz.isIdempotentElem.eq,Matrix.mul_smul,
    mul_sub,mul_one,hz.isIdempotentElem.eq,sub_self,smul_zero,add_zero]

theorem clamp_herm (hz : IsStarProjection Z) (ha : A.IsHermitian) (hc : Commute A Z) :
    (clamp Z A).IsHermitian := by
  change star _ = _
  rw [clamp,star_add,star_mul,show star Z = Z from hz.isSelfAdjoint,show star A = A from ha.eq,
    hc.eq,star_smul,star_trivial,star_sub,star_one,show star Z = Z from hz.isSelfAdjoint]

theorem clamp_out (hz : IsStarProjection Z) (hc : Commute A Z) :
    (1-Z) * clamp Z A = (2:ℝ) • (1-Z) := by
  rw [sub_mul,one_mul,clamp_left hz hc,clamp,add_sub_cancel_left]

theorem clamp_kernel (hz : IsStarProjection Z) (hc : Commute A Z) {v : d → ℂ}
    (he : clamp Z A *ᵥ v = 0) : Z *ᵥ v = v ∧ A *ᵥ v = 0 := by
  have ht : (1-Z) *ᵥ v = 0 := by
    apply smul_right_injective (d → ℂ) (by norm_num : (2:ℝ) ≠ 0)
    dsimp only
    rw [← Matrix.smul_mulVec,← clamp_out hz hc,← mulVec_mulVec,he,mulVec_zero,smul_zero]
  rw [Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at ht
  rw [clamp,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,one_mulVec,← ht,
    sub_self,smul_zero,add_zero,← mulVec_mulVec,← ht] at he
  exact ⟨ht.symm,he⟩

theorem clamp_discrete (hz : IsStarProjection Z) (hc : Commute A Z)
    (ha : Discrete A) : Discrete (clamp Z A) := by
  intro v r hv he
  by_cases hn : Z *ᵥ v = 0
  · rw [clamp,Matrix.add_mulVec,← mulVec_mulVec,hn,mulVec_zero,zero_add,Matrix.smul_mulVec,
      Matrix.sub_mulVec,one_mulVec,hn,sub_zero] at he
    exact ⟨2,by rw [(smul_left_injective ℝ hv he).symm]; norm_num⟩
  refine ha _ _ hn ?_
  rw [mulVec_mulVec,← clamp_left hz hc,← mulVec_mulVec,he,Matrix.mulVec_smul]

theorem clamp_support (hz : IsStarProjection Z) (hc : Commute A Z)
    (h : TwoGap P (clamp Z A)) : Z * P = P ∧ P * Z = P ∧ A * P = 0 := by
  have hs : (1-Z)*P = 0 := by
    apply smul_right_injective (Op d) (by norm_num : (2:ℝ) ≠ 0)
    dsimp only
    rw [← Matrix.smul_mul,← clamp_out hz hc,mul_assoc,h.kill,mul_zero,smul_zero]
  have hp : Z * P = P := by rw [sub_mul,one_mul,sub_eq_zero] at hs; exact hs.symm
  have hv := congrArg star hp
  rw [star_mul,show star P = P from h.proj.isSelfAdjoint,show star Z = Z from hz.isSelfAdjoint] at hv
  have hh := h.kill
  rw [clamp,add_mul,mul_assoc,hp,Matrix.smul_mul,hs,smul_zero,add_zero] at hh
  exact ⟨hp,hv,hh⟩

omit [DecidableEq d] in
theorem restrict_eq (hz : IsStarProjection Z) (hc : Commute A Z) : Z * A * Z = A * Z := by
  rw [← hc.eq,mul_assoc,hz.isIdempotentElem.eq]

theorem restrict_bound (hz : IsStarProjection Z) (hc : Commute A Z)
    (h : TwoGap P (clamp Z A)) : (2:ℝ) • (Z-P) ≤ A * Z := by
  obtain ⟨h₁,h₂,_⟩ := clamp_support hz hc h
  have he := compress_mono h.lower (isHermitian_iff_isSelfAdjoint.mpr hz.isSelfAdjoint)
  rwa [Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_one,h₁,sub_mul,hz.isIdempotentElem.eq,h₂,
    clamp_left hz hc,mul_assoc,hz.isIdempotentElem.eq] at he

theorem periodic_excludes (hz : IsStarProjection Z) (hb : Commute B Z)
    (hn : Discrete B) (hh : B.IsHermitian) (h : TwoGap P (clamp Z A))
    (h₁ : 1 ≤ A+B) (h₂ : A ≤ B + 1) : Z ≤ B * Z := by
  have he : 1 ≤ clamp Z B := by
    apply (clamp_discrete hz hb hn).gap (clamp_herm hz hh hb)
    intro v hv
    obtain ⟨hZ,hB⟩ := clamp_kernel hz hb hv
    apply h.no_one
    rw [clamp,Matrix.add_mulVec,← mulVec_mulVec,hZ,zero_forces_one h₁ h₂ hB,
      Matrix.smul_mulVec,Matrix.sub_mulVec,one_mulVec,hZ,sub_self,smul_zero,add_zero]
  have hle := compress_mono he (isHermitian_iff_isSelfAdjoint.mpr hz.isSelfAdjoint)
  rwa [mul_one,hz.isIdempotentElem.eq,clamp_left hz hb,mul_assoc,hz.isIdempotentElem.eq] at hle

end Majorana
end Kitaev
