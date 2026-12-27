module

public import Chiral.Tensor

/-!
# Uniqueness of the vacuum after adjoining the odd sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Majorana
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {P Q : Op n} {Z V A F : Op d}

theorem pure_state (h : IsStarProjection F) (hr : F.rank = 1) : State F := by
  refine ⟨nonneg_iff_posSemidef.mp h.nonneg,?_⟩
  rw [trace_projector h.isSelfAdjoint h.isIdempotentElem.eq,hr,Nat.cast_one]

theorem pure_compress (h : IsStarProjection F) (hr : F.rank = 1) (X : Op d) :
    F * X * F = mean F X • F := by
  let p := F.mulVecLin.rangeRestrict
  let u := p.comp (X.mulVecLin.comp F.mulVecLin.range.subtype)
  obtain ⟨c,hc,-⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    (R := ℂ) (M := F.mulVecLin.range) hr u
  have he : F * X * F = c • F := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.smul_mulVec]
    exact congrArg (fun f : F.mulVecLin.range →ₗ[ℂ] F.mulVecLin.range =>
      (f (p v)).val) hc
  have ht := congrArg trace he
  rw [trace_mul_cycle,h.isIdempotentElem.eq,trace_smul,(pure_state h hr).2,
    smul_eq_mul,mul_one] at ht
  rw [mean,ht,he]

theorem two_kernel (h : TwoGap F A) (ha : A * V = 0) : F * V = V := by
  apply Matrix.mulVec_injective
  funext v
  have hk := kernel_order (smul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.proj.one_sub.nonneg)
    h.lower (v := V *ᵥ v) (by rw [mulVec_mulVec,ha,zero_mulVec])
  rw [Matrix.smul_mulVec,smul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    Matrix.sub_mulVec,one_mulVec,sub_eq_zero,mulVec_mulVec] at hk
  exact hk.symm

theorem two_odd (h : TwoGap F A) (ha : A * V = V) : V = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact h.no_one (by rw [mulVec_mulVec,ha])

theorem clamp_mul (hz : Z * V = V) (A : Op d) : clamp Z A * V = A * V := by
  rw [clamp,add_mul,mul_assoc,hz,Matrix.smul_mul,sub_mul,one_mul,hz,sub_self,smul_zero,add_zero]

theorem excite (h : Legs U) (hp : Polar P) (i : n) (hv : form U P * V = 0) :
    form (star U) P * (U i * V) = U i * V := by
  have he := congrArg (· * V) (h.move_form P i)
  have hr : Majorana.row U (P-Pᵀ) i = Majorana.row U P i - Majorana.row U (1-P) i := by
    simp only [hp.comp,Majorana.row,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  have ht := (empty_iff hp).mpr hv i
  have hj := congrArg (· * V) (row_split U P i)
  rw [add_mul,ht,zero_add] at hj
  rwa [sub_mul,mul_assoc,hv,mul_zero,mul_assoc,zero_sub,hr,sub_mul,ht,hj,zero_sub,
    neg_inj] at he

theorem odd_vanish (h : Legs U) (hp : Polar P) (i : n)
    (hz : Commute Z (star (U i))) (hf : TwoGap F (clamp Z (form U P)))
    (hv : Z * V = V) (ha : form (star U) P * V = 0) : V = 0 := by
  have hh := excite h.dual hp i ha
  rw [star_star,Pi.star_apply] at hh
  have hk : Z * (star (U i) * V) = star (U i) * V := by
    rw [← mul_assoc,hz.eq,mul_assoc,hv]
  have ht := two_odd hf ((clamp_mul hk _).trans hh)
  rw [← one_mul V,← (h.unit i).2,mul_assoc,ht,mul_zero]

def grade (d : Type) [DecidableEq d] : Op (d ⊕ d) := fromBlocks 1 0 0 (-1)
def plus (F : Op d) : Op (d ⊕ d) := fromBlocks F 0 0 0
def both (Z : Op d) : Op (d ⊕ d) := fromBlocks Z 0 0 Z

omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
theorem gamma_star (U : n → Op d) (i : n) : star (gamma U i) = gamma U i := by
  simp [gamma,star_eq_conjTranspose,fromBlocks_conjTranspose]

omit [Fintype n] [DecidableEq n] [DecidableEq d] in
theorem gamma_prod (U : n → Op d) (i j : n) : gamma U i * gamma U j =
    fromBlocks (star (U i) * U j) 0 0 (U i * star (U j)) := by
  simp [gamma,fromBlocks_multiply]

omit [Fintype n] [DecidableEq n] in
theorem gamma_graded (h : Legs U) : Graded (gamma U) (grade d) where
  gen i := ⟨gamma_star U i,by rw [gamma_prod,(h.unit i).1,(h.unit i).2,fromBlocks_one]⟩
  skew i j hij := by
    have he := h.dual.skew i j hij
    simp only [Pi.star_apply,star_star] at he
    rw [gamma_prod,gamma_prod,h.skew i j hij,he]
    ext (_|_) (_|_) <;> simp
  refl := by
    constructor
    · simp [IsHermitian,grade,fromBlocks_conjTranspose]
    simp [grade,fromBlocks_multiply,fromBlocks_one]
  neg i := by
    simp only [gamma,grade,fromBlocks_multiply]
    ext (_|_) (_|_) <;> simp

omit [DecidableEq n] [DecidableEq d] in
theorem form_gamma (U : n → Op d) (P : Op n) : form (gamma U) P =
    fromBlocks (form U P) 0 0 (form (star U) P) := by
  simp only [form_eq,gamma_star,gamma_prod,Pi.star_apply,star_star]
  ext (_|_) (_|_) <;> simp [Matrix.sum_apply]

theorem gamma_support (h : Legs U) (hp : Polar P) (i : n)
    (hz : Commute Z (star (U i))) (hf : TwoGap F (clamp Z (form U P)))
    (W : Op (d ⊕ d)) (hw : both Z * W = W) (ha : form (gamma U) P * W = 0) :
    plus F * W = W := by
  rw [← fromBlocks_toBlocks W] at hw ha ⊢
  rw [form_gamma] at ha
  simp only [both,plus,fromBlocks_multiply,zero_mul,zero_add,add_zero,
    fromBlocks_inj] at hw ha ⊢
  rw [← fromBlocks_zero,fromBlocks_inj] at ha
  exact ⟨two_kernel hf ((clamp_mul hw.1 _).trans ha.1),
    two_kernel hf ((clamp_mul hw.2.1 _).trans ha.2.1),
    (odd_vanish h hp i hz hf hw.2.2.1 ha.2.2.1).symm,
    (odd_vanish h hp i hz hf hw.2.2.2 ha.2.2.2).symm⟩

end Swap
end Kitaev
