module

public import Chiral.FluxPenalty

/-!
# Local occupation of high modes, including in sectors with a singular hopping matrix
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
variable {A B S T : Op n} {U : n → Op d} {t : ℝ}

/-- No choice of a polarization on the zero modes is needed. -/
def energyPart (A : Op n) := magnitude A + A

theorem part_pos (h : star A = A) : 0 ≤ energyPart A := by
  change 0 ≤ CFC.abs A + A
  rw [CFC.abs_add_self A h,two_smul]
  exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)

theorem part_disjoint (h : star A = A) (hs : Aᵀ = -A) :
    energyPart A * (energyPart A)ᵀ = 0 := by
  rw [energyPart,transpose_add,mag_real h hs,hs,← sub_eq_add_neg,add_mul,mul_sub,mul_sub,
    mag_sq h,(mag_comm h).eq]
  abel

theorem annihilate {X Y Z : Op n} (hx : 0 ≤ X) (hy : X ≤ Y) (hz : Y*Z = 0) :
    X * Z = 0 := by
  obtain ⟨F,_⟩ := eigenbasis_exists (isHermitian_iff_isSelfAdjoint.mpr hx.isSelfAdjoint)
  apply frame_ext F
  intro i
  rw [zero_mulVec,← mulVec_mulVec]
  apply kernel_order hx hy
  rw [mulVec_mulVec,hz,zero_mulVec]

theorem isotropic (h : star A = A) (hs : Aᵀ = -A)
    (ht : 0 < t) (hp : 0 ≤ S) (he : t • S ≤ energyPart A) :
    S * Sᵀ = 0 := by
  have ha := annihilate (smul_nonneg ht.le hp) he (part_disjoint h hs)
  rw [Matrix.smul_mul,smul_eq_zero] at ha
  have hh := congrArg Matrix.transpose (ha.resolve_left ht.ne')
  rw [transpose_mul,transpose_transpose,transpose_zero] at hh
  have hb := annihilate (smul_nonneg ht.le hp) he hh
  rwa [Matrix.smul_mul,smul_eq_zero,or_iff_right ht.ne'] at hb

/-- A projection onto only some annihilators still gives an integer-valued count. -/
theorem partial_count (hu : Legs U) (hp : IsStarProjection S) (hs : S * Sᵀ = 0) :
    Discrete (form U S) := by
  suffices ∀ (k : ℕ) (V : n → Op d), Legs V → ∀ (x : d → ℂ) (r : ℝ), x ≠ 0 →
      form V S *ᵥ x = r • x → r < k → ∃ a : ℕ, r = a by
    intro x r hx he
    obtain ⟨k,hk⟩ := exists_nat_gt r
    exact this k U hu x r hx he hk
  intro k
  induction k with
  | zero =>
    intro V _ x r hx he hr
    exact ((not_lt_of_ge (eigen_nonneg (form_nonneg V hp.nonneg) hx he)) (by simpa using hr)).elim
  | succ k ih =>
    intro V hv x r hx he hr
    by_cases hz : r = 0
    · exact ⟨0,by simp [hz]⟩
    obtain ⟨i,hi⟩ : ∃ i, row V S i *ᵥ x ≠ 0 := by
      by_contra! hn
      have hs' : star S * S = S := by
        rw [show star S = S from hp.isSelfAdjoint,hp.isIdempotentElem.eq]
      have hn' : form V S *ᵥ x ≠ 0 := he ▸ smul_ne_zero hz hx
      apply hn'
      rw [← hs',form_sq]
      simp only [Matrix.smul_mulVec,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,hn,
        Matrix.mulVec_zero,Finset.sum_const_zero,smul_zero]
    have hc := hv.row_move S S i
    rw [mul_sub,hp.isIdempotentElem.eq,hs,sub_zero] at hc
    have hb := congrArg (fun M : Op d => M *ᵥ x) hc
    simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul] at hb
    obtain ⟨a,ha⟩ := ih (star V) hv.dual _ (r-1) hi (by
      rw [sub_smul,one_smul]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hb).symm))
      (by push_cast at hr; linarith)
    exact ⟨a+1,by push_cast; linarith⟩

end Shell
end Kitaev
