module

public import Chiral.LowRelative
public import Chiral.Under

/-!
# The low eigenspaces are unchanged by a relatively small term vanishing there
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H J X Y Z D P Q R V W : Op d} {B F : Frame d} {s t u a b g e f : ℝ}

structure Protected (H D : Op d) (b a : ℝ) : Prop where
  herm : H.IsHermitian
  term : D.IsHermitian
  kills : Kills H (E H 1+b) D
  bound : Bounds D (a • aboveFirst H)

theorem Protected.model (h : Protected H D b a) : (H+D).IsHermitian := h.herm.add h.term

theorem Protected.floor (h : Protected H D b a) (ha : a ≤ 1/2) :
    (1/2:ℝ) • aboveFirst H ≤ aboveFirst H + D := by
  have he := h.bound.2.trans (smul_le_smul_of_nonneg_right ha (first_lower h.herm))
  have hv := add_le_add_left he (D+(1/2:ℝ) • aboveFirst H)
  rw [← add_assoc,neg_add_cancel,zero_add,add_comm D,← add_assoc,← add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul] at hv
  exact hv

theorem Protected.comm (h : Protected H D b a) (c : Chart H) :
    Commute (H+D) (under c (E H 1+b)) := by
  have hd := under_kill c h.kills
  have hv := congrArg star hd
  rw [star_mul,h.term.star_eq,(under_proj _ _).isSelfAdjoint.star_eq,star_zero] at hv
  exact (under_comm _ _ (Commute.refl H)).symm.add_left (hd.trans hv.symm)

theorem Protected.beyond (h : Protected H D b a) (ha : a ≤ 1/2) (c : Chart H) (s : ℝ) :
    (b/2+E H 1-s) • (1-under c (E H 1+b)) ≤
      (H+D-s • (1:Op d)) * (1-under c (E H 1+b)) := by
  let Q := Shell.beyond c (E H 1+b)
  have hp : IsStarProjection Q := beyond_proj _ _
  have hc : Commute (H+D) Q := by
    simpa only [under,sub_sub_cancel] using (Commute.one_right (H+D)).sub_right (h.comm c)
  have he : Commute (aboveFirst H) Q :=
    (beyond_comm _ _).sub_left ((Commute.one_left _).smul_left _)
  have hv : b • Q ≤ aboveFirst H * Q := beyond_cost h.herm c le_rfl
  have hf := compress_mono (h.floor ha) (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint)
  rw [Matrix.mul_smul,Matrix.smul_mul,he.symm.eq,mul_assoc,hp.isIdempotentElem.eq,
    show aboveFirst H + D = H+D-E H 1 • (1:Op d) by unfold aboveFirst; abel,
    mul_sub,sub_mul,hc.symm.eq,mul_assoc,hp.isIdempotentElem.eq,compress_scalar hp] at hf
  have ht := (smul_le_smul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1/2)).trans hf
  rw [smul_smul,show (1/2:ℝ)*b = b/2 by ring,le_sub_iff_add_le,← add_smul] at ht
  rw [under,sub_sub_cancel,sub_smul,sub_mul,Matrix.smul_mul,one_mul]
  exact sub_le_sub ht le_rfl

theorem Protected.to_old (h : Protected H D b a) (ha : a ≤ 1/2)
    (hs : s < E H 1+b/2) (hy : (H+D)*Y = s • Y) : H * Y = s • Y := by
  let c := chart h.herm.star_eq
  have hv := Coupled.reduced_right (under_proj c _) ((h.comm c).sub_left
    ((Commute.one_left _).smul_left s)) (show 0 < b/2+E H 1-s by linarith) (h.beyond ha c s)
  have he : (H+D-s • (1:Op d)) * Y = 0 := by
    rw [sub_mul,hy,Matrix.smul_mul,one_mul,sub_self]
  have ht := congrArg (· * Y) hv
  rw [mul_assoc,he,mul_zero,sub_mul,one_mul,eq_comm,sub_eq_zero] at ht
  have hd : D*Y = 0 := by
    conv_lhs => rhs; rw [ht]
    rw [← mul_assoc,under_kill c h.kills,zero_mul]
  rwa [add_mul,hd,add_zero] at hy

theorem Protected.from_old (h : Protected H D b a)
    (hs : s ≤ E H 1+b) (hy : H*Y = s • Y) : (H+D) * Y = s • Y := by
  rw [add_mul,h.kills.mul hs hy,add_zero,hy]

end Iteration
end Kitaev
