module

public import Chiral.VacSupport

/-!
# Comparison on the physical sector, without expanding a local observable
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
variable {U : n → Op d} {P Q : Op n} {Z V X R F : Op d} {ε : ℝ}

theorem proj_norm (h : IsStarProjection Z) : ‖Z‖ ≤ 1 := by
  have ht : ‖star Z * Z‖ = ‖Z‖ * ‖Z‖ := CStarRing.norm_star_mul_self
  rw [show star Z = Z from h.isSelfAdjoint,h.isIdempotentElem.eq] at ht
  nlinarith [sq_nonneg (‖Z‖-1)]

theorem compress_norm (h : IsStarProjection Z) (X : Op d) : ‖Z * X * Z‖ ≤ ‖X‖ := by
  calc
    _ ≤ ‖Z * X‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ 1 * ‖X‖ * 1 := by
      gcongr
      · exact (norm_mul_le _ _).trans (by gcongr; exact proj_norm h)
      exact proj_norm h
    _ = _ := by ring

def extend (hv : V ∈ unitary (Op d)) : Op d →⋆ₐ[ℂ] Op (d ⊕ d) where
  toFun X := fromBlocks X 0 0 (dress V X)
  map_one' := by rw [dress_one hv,fromBlocks_one]
  map_zero' := by simp [dress,fromBlocks_zero]
  map_mul' X Y := by simp [fromBlocks_multiply,dress_mul hv]
  map_add' X Y := by simp [fromBlocks_add,dress_add]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    dress_smul,dress_one hv,← show fromBlocks (1 : Op d) 0 0 (1 : Op d) = 1 from fromBlocks_one,fromBlocks_smul,smul_zero]
  map_star' X := by simp [dress,star_eq_conjTranspose,fromBlocks_conjTranspose,mul_assoc]

theorem extend_apply (hv : V ∈ unitary (Op d)) (X : Op d) :
    extend hv X = fromBlocks X 0 0 (dress V X) := rfl

theorem even_extend (hv : V ∈ unitary (Op d)) (X : Op d) : Commute (grade d) (extend hv X) := by
  simp [Commute,SemiconjBy,extend_apply,grade,fromBlocks_multiply]

omit [Fintype n] [DecidableEq n] in
theorem exterior_extend (h : Legs U) (r i : n) (hx : Commute (star (U r) * U i) X) :
    Commute (gamma U i) (extend (h.unit r) X) := by
  have hy : Commute (star (U i) * U r) X := by
    by_cases hi : i = r
    · subst i; exact hx
    rw [h.skew i r hi]
    exact hx.neg_left
  have h₁ : star (U i) * dress (U r) X = X * star (U i) := by
    rw [dress,← mul_assoc,← mul_assoc,hy.eq,mul_assoc,mul_assoc,(h.unit r).2,mul_one]
  have h₂ : U i * X = dress (U r) X * U i := by
    rw [dress,mul_assoc,mul_assoc,← hx.eq,← mul_assoc,← mul_assoc,(h.unit r).2,one_mul]
  simp only [Commute,SemiconjBy,gamma,extend_apply,fromBlocks_multiply,
    zero_mul,mul_zero,zero_add,add_zero,h₁,h₂]

omit [Fintype d] [DecidableEq d] in
theorem plus_herm (h : F.IsHermitian) : (plus F).IsHermitian := by
  simp [IsHermitian,plus,fromBlocks_conjTranspose,h.eq]

theorem plus_state (h : IsStarProjection F) (hr : F.rank = 1) : State (plus F) := by
  have hp : IsStarProjection (plus F) :=
    ⟨by simp [IsIdempotentElem,plus,fromBlocks_multiply,h.isIdempotentElem.eq],
      (plus_herm h.isSelfAdjoint).eq⟩
  refine ⟨nonneg_iff_posSemidef.mp hp.nonneg,?_⟩
  convert (pure_state h hr).2 using 1
  simp [plus,trace,Fintype.sum_sum_type]

theorem plus_mean (hv : V ∈ unitary (Op d)) (R X : Op d) :
    mean (plus R) (extend hv X) = mean R X := by
  simp [mean,plus,extend_apply,fromBlocks_multiply,trace,Fintype.sum_sum_type]

theorem plus_compress (hv : V ∈ unitary (Op d)) (h : IsStarProjection F) (hr : F.rank = 1)
    (X : Op d) : plus F * extend hv X * plus F = mean F X • plus F := by
  simp only [plus,extend_apply,fromBlocks_multiply,mul_zero,zero_mul,add_zero,
    pure_compress h hr,fromBlocks_smul,smul_zero]

omit [DecidableEq n] in
theorem plus_kill (h : form U P * R = 0) : form (gamma U) P * plus R = 0 := by
  simp [form_gamma,plus,fromBlocks_multiply,h,fromBlocks_zero]

omit [DecidableEq d] in
theorem both_plus (h : Z * R = R) : both Z * plus R = plus R := by
  simp [both,plus,fromBlocks_multiply,h]

theorem both_grade (Z : Op d) : Commute (both Z) (grade d) := by
  simp [Commute,SemiconjBy,both,grade,fromBlocks_multiply]

omit [Fintype n] [DecidableEq n] [DecidableEq d] in
theorem both_gamma (hz : Z.IsHermitian) (i : n) (hc : Commute (U i) Z) :
    Commute (both Z) (gamma U i) := by
  have ht := congrArg star hc.eq
  rw [star_mul,star_mul,hz.star_eq] at ht
  simp only [Commute,SemiconjBy,both,gamma,fromBlocks_multiply,mul_zero,zero_mul,
    zero_add,add_zero,hc.eq,ht]

def Nearby (U : n → Op d) (r : n) (Z X : Op d) (P Q : Op n) (ε : ℝ) :=
  ∀ i j, ¬Commute (star (U r) * U i) (Z * X * Z) →
    ¬Commute (star (U r) * U j) (Z * X * Z) → ‖P i j - Q i j‖ ≤ ε

/-- Only commutators in the physical algebra and the corresponding entries of the
one-particle projections are needed. In particular the constant does not depend
on the many-body dimension. -/
theorem physical_bound (h : Legs U) (r : n)
    (hz : IsStarProjection Z) (hc : ∀ i, Commute (U i) Z)
    (hp : Polar P) (hq : Polar Q)
    (hr : TwoGap R (clamp Z (form U P))) (hr' : R.rank = 1)
    (hf : TwoGap F (clamp Z (form U Q))) (hf' : F.rank = 1)
    (he : Nearby U r Z X P Q ε) (he' : 0 ≤ ε) :
    ‖mean F X - mean R X‖ ≤ 4 * (Fintype.card n:ℝ)^2 * ε * ‖X‖ := by
  have hh : Z.IsHermitian := hz.isSelfAdjoint
  obtain ⟨hZ,-,hR⟩ := clamp_support hz (form_commutes hh hc P) hr
  obtain ⟨hY,-,hF⟩ := clamp_support hz (form_commutes hh hc Q) hf
  have hu := h.unit r
  have ha : Commute Z (star (U r)) := by
    have ht := congrArg star (hc r).eq
    rwa [star_mul,star_mul,hh.star_eq] at ht
  let Y := Z * X * Z
  have hl : CloseOn (gamma U) (extend hu Y) P Q ε :=
    fun i j hi hj => he i j (fun t => hi (exterior_extend h _ _ t))
      (fun t => hj (exterior_extend h _ _ t))
  have hb := (gamma_graded h).local_bound (even_extend hu Y) hp hq
    (plus_state hr.proj hr') (plus_state hf.proj hf') (plus_kill hR) (plus_kill hF)
    hl he' (both_plus hZ) (fun i => both_gamma hh i (hc i)) (both_grade _)
    (plus_herm hf.proj.isSelfAdjoint) (gamma_support h hq r ha hf)
    (plus_compress hu hf.proj hf' Y)
  rw [plus_mean,show mean F Y = mean F X from (pure_state hf.proj hf').compress hh hY X,
    show mean R Y = mean R X from (pure_state hr.proj hr').compress hh hZ X] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    ((NonUnitalStarAlgHom.norm_apply_le (extend hu) Y).trans (compress_norm hz X))
    (by positivity))

end Swap
end Kitaev
