module

public import Chiral.HighRows

/-!
# Isometric embeddings in a graded and a tensor-product corner
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {X Y R F P V : Op d} {B : Op n}

def upperCopy : Op d →⋆ₙₐ[ℂ] Op (d ⊕ d) where
  toFun := plus
  map_zero' := fromBlocks_zero
  map_add' A B := by simp [plus,fromBlocks_add]
  map_mul' A B := by simp [plus,fromBlocks_multiply]
  map_smul' z A := by simp [plus,fromBlocks_smul]
  map_star' A := by simp [plus,star_eq_conjTranspose,fromBlocks_conjTranspose]

theorem upper_injective : Function.Injective (upperCopy (d := d)) := by
  intro A B h
  ext i j
  exact congrFun (congrFun h (.inl i)) (.inl j)

theorem norm_plus (A : Op d) : ‖plus A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map upperCopy upper_injective A

theorem plus_proj (h : IsStarProjection P) : IsStarProjection (plus P) :=
  ⟨by change upperCopy P * upperCopy P = upperCopy P
      rw [← map_mul,h.isIdempotentElem.eq],by
    change star (upperCopy P) = upperCopy P
    rw [← map_star,h.isSelfAdjoint.star_eq]⟩

def corner (h : IsStarProjection F) : Op d →⋆ₙₐ[ℂ] Op (d × d) where
  toFun A := A ⊗ₖ F
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker _ _ _
  map_mul' A B := by rw [← mul_kronecker_mul,h.isIdempotentElem.eq]
  map_smul' z A := smul_kronecker _ _ _
  map_star' A := by
    rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_kronecker,
      ← star_eq_conjTranspose F,h.isSelfAdjoint.star_eq]

omit [DecidableEq d] in
theorem corner_injective (h : IsStarProjection F) (hn : F ≠ 0) : Function.Injective (corner h) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  intro A B he
  ext u v
  exact mul_right_cancel₀ (show F i j ≠ 0 from hj) (congrFun (congrFun he (u,i)) (v,j))

theorem norm_corner (h : IsStarProjection F) (hn : F ≠ 0) (A : Op d) :
    ‖A ⊗ₖ F‖ = ‖A‖ := NonUnitalStarAlgHom.norm_map (corner h) (corner_injective h hn) A

theorem tensor_le (A B : Op d) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have he : A ⊗ₖ B = left A * right B := by
    rw [left_app,right_app,← mul_kronecker_mul,mul_one,one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le left A)
    (NonUnitalStarAlgHom.norm_apply_le right B) (norm_nonneg _) (norm_nonneg _))

theorem lower_norm (A : Op d) : ‖fromBlocks (0:Op d) 0 A (0:Op d)‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq,← CStarRing.norm_star_mul_self,← CStarRing.norm_star_mul_self,
    star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply]
  simpa [plus,star_eq_conjTranspose] using norm_plus (star A*A)

end Shell
end Kitaev
