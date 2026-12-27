module

public import Chiral.Count

/-!
# Transporting a two-quantum gap without a choice of continuous eigenvectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B P Q Z : Op d}

structure TwoGap (P A : Op d) : Prop where
  proj : IsStarProjection P
  kill : A * P = 0
  lower : (2:ℝ) • (1-P) ≤ A

theorem TwoGap.pos (h : TwoGap P A) : 0 ≤ A :=
  (smul_nonneg (by norm_num : 0 ≤ (2:ℝ)) h.proj.one_sub.nonneg).trans h.lower

theorem TwoGap.kill_left (h : TwoGap P A) : P * A = 0 := by
  have he := congrArg star h.kill
  rwa [star_mul,show star P = P from h.proj.isSelfAdjoint,show star A = A from h.pos.isSelfAdjoint,
    star_zero] at he

theorem TwoGap.no_one (h : TwoGap P A) {v : d → ℂ} (hv : A *ᵥ v = v) : v = 0 := by
  have hp : P *ᵥ v = 0 := by
    rw [← hv,mulVec_mulVec,h.kill_left,zero_mulVec]
  have he := eval_mono h.lower v
  have hi : (1-P) *ᵥ v = v := by rw [Matrix.sub_mulVec,one_mulVec,hp,sub_zero]
  rw [eval_scalar hi,hv] at he
  by_contra hn
  linarith only [he,mass_pos hn]

theorem TwoGap.before (h : TwoGap P A) {k : ℕ} (hk : k < P.rank) : E A (k+1) ≤ 0 := by
  apply upper_by_subspace (isHermitian_iff_isSelfAdjoint.mpr h.pos.isSelfAdjoint) h.proj hk
  rw [h.kill_left,zero_mul,zero_smul]

theorem TwoGap.after (h : TwoGap P A) {k : ℕ}
    (hk : P.rank ≤ k) (hd : k < Fintype.card d) : 2 ≤ E A (k+1) := by
  have he : (1-P)*A*(1-P) = A := by
    rw [sub_mul,one_mul,h.kill_left,sub_zero,mul_sub,mul_one,h.kill,sub_zero]
  exact lower_by_subspace (isHermitian_iff_isSelfAdjoint.mpr h.pos.isSelfAdjoint)
    h.proj (Nat.lt_succ_of_le hk) hd (he.symm ▸ h.lower)

theorem TwoGap.transport {M : ℝ → Op d} (h : TwoGap P (M 0))
    (hc : ContinuousOn M (Set.Icc 0 1)) (hh : ∀ t ∈ Set.Icc (0:ℝ) 1, (M t).IsHermitian)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, Discrete (M t)) :
    ∃ Q, TwoGap Q (M 1) ∧ Q.rank = P.rank := by
  have ht := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨V,hV⟩ := eigenbasis_exists (hh 1 ht)
  have he (i : Fin (Fintype.card d)) (hi : i.val < P.rank) : E (M 1) (i.val+1) = 0 := by
    obtain ⟨a,ha⟩ := (hd _ ht).E (hh _ ht) i.isLt
    refine le_antisymm ((discrete_path hc hh hd i.isLt).le.trans (h.before hi)) ?_
    rw [ha]; positivity
  refine ⟨cut V P.rank,⟨cut_proj _ _,?_,?_⟩,cut_rank _ (rank_le_card_width _)⟩
  · apply frame_ext V
    intro i
    rw [← mulVec_mulVec,cut_action,zero_mulVec]
    split
    next hi => rw [hV.real_action,he i hi,zero_smul]
    exact mulVec_zero _
  rw [← sub_nonneg]
  apply diagonal_nonneg V
  intro i
  rw [Matrix.sub_mulVec,hV.real_action,Matrix.smul_mulVec,Matrix.sub_mulVec,
    one_mulVec,cut_action]
  split
  next hi =>
    exact ⟨0,le_rfl,by rw [he i hi,sub_self,smul_zero,sub_zero]⟩
  next hi =>
    have ht' := (h.after (not_lt.mp hi) i.isLt).trans (discrete_path hc hh hd i.isLt).ge
    exact ⟨_,sub_nonneg.mpr ht',by rw [sub_zero,sub_smul]⟩

omit [DecidableEq d] in
theorem kernel_order {v : d → ℂ} (ha : 0 ≤ A) (hle : A ≤ B)
    (hv : B *ᵥ v = 0) : A *ᵥ v = 0 := by
  apply (nonneg_iff_posSemidef.mp ha).dotProduct_mulVec_zero_iff.mp
  apply le_antisymm _ ((nonneg_iff_posSemidef.mp ha).dotProduct_mulVec_nonneg v)
  have he := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  rwa [Matrix.sub_mulVec,hv,dotProduct_sub,dotProduct_zero,sub_nonneg] at he

theorem zero_forces_one {v : d → ℂ} (h₁ : 1 ≤ A+B) (h₂ : A ≤ B + 1)
    (hv : B *ᵥ v = 0) : A *ᵥ v = v := by
  have ha : A+B-1 ≤ B+B := by
    rw [sub_le_iff_le_add,add_right_comm B B 1]
    exact add_le_add h₂ le_rfl
  have he := kernel_order (sub_nonneg.mpr h₁) ha (by rw [Matrix.add_mulVec,hv,add_zero])
  rw [Matrix.sub_mulVec,Matrix.add_mulVec,hv,add_zero,one_mulVec,sub_eq_zero] at he
  exact he

theorem Discrete.gap (h : Discrete A) (ha : A.IsHermitian)
    (hn : ∀ v, A *ᵥ v = 0 → v = 0) : 1 ≤ A := by
  obtain ⟨V,hV⟩ := eigenbasis_exists ha
  rw [← sub_nonneg]
  apply diagonal_nonneg V
  intro i
  obtain ⟨a,he⟩ := h.E ha i.isLt
  have hx := hV.real_action i
  rw [he] at hx
  have hp : 1 ≤ a := by
    by_contra! hz
    rw [show a = 0 by omega,Nat.cast_zero,zero_smul] at hx
    exact V.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp (hn _ hx))
  refine ⟨(a:ℝ)-1,sub_nonneg.mpr (by exact_mod_cast hp),?_⟩
  rw [Matrix.sub_mulVec,hx,one_mulVec,sub_smul,one_smul]

end Majorana
end Kitaev
