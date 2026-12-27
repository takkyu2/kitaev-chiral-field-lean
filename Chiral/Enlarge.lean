module

public import Chiral.HalfCut

/-!
# Nested occupation tests without a gap in the compressed one-particle spectrum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {S T B F D X : Op n}

def test (F D : Op n) := dress F D

omit [DecidableEq n] in
theorem test_nn (F : Op n) (hd : 0 ≤ D) : 0 ≤ test F D := dress_nonneg _ hd

theorem test_le (F : Op n) (hd : D ≤ 1) : test F D ≤ F * star F := by
  apply (dress_mono F hd).trans_eq
  rw [dress,mul_one]

theorem one_sub_herm (h : IsStarProjection S) : (1-S).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr h.one_sub.isSelfAdjoint

theorem comp_nn (h : IsStarProjection S) (ht : 0 ≤ T) :
    0 ≤ (1-S)*T*(1-S) := by
  simpa using compress_mono ht (one_sub_herm h)

theorem proj_le (h : IsStarProjection S) : S ≤ 1 := sub_nonneg.mp h.one_sub.nonneg

theorem absorber (h : IsStarProjection S) (hT : 0 ≤ T) (hc : T ≤ S) : T*S = T := by
  have he := annihilate hT hc (Z := 1-S) (by rw [mul_sub,mul_one,h.isIdempotentElem.eq,sub_self])
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at he

theorem left_absorb (h : IsStarProjection S) (hT : 0 ≤ T) (hc : T ≤ S) : S*T = T := by
  have he := congrArg star (absorber h hT hc)
  rwa [star_mul,h.isSelfAdjoint.star_eq,hT.isSelfAdjoint.star_eq] at he

structure Enlarges (S T B : Op n) : Prop where
  proj : IsStarProjection B
  more : S ≤ B
  cost : B ≤ (5:ℝ) • S + (4:ℝ) • T
  residual : ∀ X : Op n, ‖(1-B)*X‖ ≤ 2 * ‖(1-T)*((1-S)*X)‖

theorem enlarge (h : IsStarProjection S) (ht : 0 ≤ T) (hu : T ≤ 1) :
    ∃ B, Enlarges S T B := by
  obtain ⟨P,hp⟩ := half_exists (comp_nn h ht)
  have hr : P*S = 0 := annihilate hp.proj.nonneg hp.cost (by
    rw [Matrix.smul_mul,mul_assoc _ (1-S),sub_mul (1:Op n) S S,one_mul,h.isIdempotentElem.eq,
      sub_self,mul_zero,smul_zero])
  have hl := congrArg star hr
  rw [star_mul,h.isSelfAdjoint.star_eq,hp.proj.isSelfAdjoint.star_eq,star_zero] at hl
  have hq : IsStarProjection (S+P) := by
    constructor
    · change (S+P)*(S+P) = S+P
      rw [add_mul,mul_add,mul_add,hr,hl,h.isIdempotentElem.eq,hp.proj.isIdempotentElem.eq,add_zero,zero_add]
    change star _ = _
    rw [star_add,h.isSelfAdjoint.star_eq,hp.proj.isSelfAdjoint.star_eq]
  refine ⟨S+P,hq,le_add_of_nonneg_right hp.proj.nonneg,?_,?_⟩
  · apply (add_le_add (le_refl S) (hp.cost.trans
      (smul_le_smul_of_nonneg_left (trimmed ht hu h) (by norm_num)))).trans_eq
    rw [smul_smul,smul_add,show (5:ℝ) = 1+2*2 by norm_num,show (4:ℝ) = 2*2 by norm_num,
      add_smul,one_smul]
    abel
  intro X
  have he : 1-(S+P) = (1-P)*(1-S) := by rw [mul_sub,mul_one,sub_mul,hr,one_mul]; abel
  rw [he,mul_assoc]
  apply (hp.discard _).trans
  have hv : (1-(1-S)*T*(1-S))*((1-S)*X) = (1-S)*((1-T)*((1-S)*X)) := by
    have hm : (1-S)*((1-S)*X) = (1-S)*X := by rw [← mul_assoc,h.one_sub.isIdempotentElem.eq]
    rw [sub_mul,one_mul,mul_assoc _ (1-S) ((1-S)*X),hm,mul_assoc,
      sub_mul (1:Op n) T,one_mul,mul_sub,hm]
  rw [hv]
  gcongr
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (Swap.proj_norm h.one_sub)
    (norm_nonneg _)).trans_eq (one_mul _))

end Shell
end Kitaev
