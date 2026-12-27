module

public import Chiral.LocalNumber
public import Chiral.JointBlock

/-!
# Exact detection of nonempty high-mode sectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {A B S T : Op n} {U : n → Op d} {t : ℝ} {R P Q X : Op d}

structure Empty (R X : Op d) : Prop where
  proj : IsStarProjection R
  kill : X * R = 0
  gap : 1-R ≤ X

theorem Empty.full (h : Empty R X) {Y : Op d} (hy : X * Y = 0) : R * Y = Y := by
  have he := annihilate h.proj.one_sub.nonneg h.gap hy
  rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at he

theorem Empty.nested {Y : Op d} (h : Empty R X) (k : Empty P Y) (hn : X ≤ Y) :
    R * P = P := h.full (annihilate (h.proj.one_sub.nonneg.trans h.gap) hn k.kill)

theorem Empty.comm (h : Empty R X) (hy : IsSelfAdjoint Q) (hc : Commute X Q) :
    Commute R Q := by
  have ht : R * (Q*R) = Q*R := h.full (by rw [← mul_assoc,hc.eq,mul_assoc,h.kill,mul_zero])
  have hu := congrArg star ht
  simp only [star_mul,h.proj.isSelfAdjoint.star_eq,hy.star_eq,mul_assoc] at hu
  exact hu.symm.trans ht

theorem empty_exists (hx : 0 ≤ X) (hd : Discrete X) : ∃ R, Empty R X := by
  have hh := isHermitian_iff_isSelfAdjoint.mpr hx.isSelfAdjoint
  obtain ⟨R,hR,hr⟩ := Frequency.spectral_block hh 0
  simp only [zero_smul] at hr
  have hk := (hr R).mp hR.isIdempotentElem.eq
  have hu := congrArg star hk
  rw [star_mul,hR.isSelfAdjoint.star_eq,hx.isSelfAdjoint.star_eq,star_zero] at hu
  refine ⟨R,hR,hk,?_⟩
  obtain ⟨V,hV⟩ := eigenbasis_exists hh
  rw [← sub_nonneg]
  apply diagonal_nonneg V
  intro i
  obtain ⟨a,ha⟩ := hd.E hh i.isLt
  have hi := hV.real_action i
  rw [ha] at hi
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,one_mulVec,hi]
  by_cases hz : a = 0
  · have hb := Frequency.block_l hV i
    rw [Frequency.val,ha,hz,Nat.cast_zero,zero_smul] at hb
    have he := congrArg (fun M : Op d => M *ᵥ (V i).ofLp) ((hr _).mpr hb)
    simp only [← mulVec_mulVec,pure_action_frame,ite_true] at he
    exact ⟨0,le_rfl,by rw [he,sub_self,sub_zero,hz,Nat.cast_zero]⟩
  have hn : (a:ℝ) ≠ 0 := by exact_mod_cast hz
  have he := congrArg (fun M : Op d => M *ᵥ (V i).ofLp) hu
  rw [← mulVec_mulVec,zero_mulVec,hi,Matrix.mulVec_smul,smul_eq_zero] at he
  exact ⟨(a:ℝ)-1,sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz),
    by rw [he.resolve_left hn,sub_zero,sub_smul,one_smul]⟩

theorem local_empty (h : star A = A) (hs : Aᵀ = -A) (hu : Legs U)
    (ht : 0 < t) (hp : IsStarProjection S) (he : t • S ≤ energyPart A) :
    ∃ R, Empty R (form U S) :=
  empty_exists (form_nonneg _ hp.nonneg)
    (partial_count hu hp (isotropic h hs ht hp.nonneg he))

end Shell
end Kitaev
