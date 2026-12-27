module

public import Chiral.VacuumExchange
public import Chiral.MixCompare

/-!
# Operator-valued vacuum expectation on the auxiliary copy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

structure Atom (F : Op d) : Prop where
  proj : IsStarProjection F
  state : State F
  compress : ∀ X, F * X * F = mean F X • F

omit [DecidableEq d] in
theorem Atom.ne (h : Atom F) : F ≠ 0 := by
  intro he
  have ht := h.state.2
  simp [he] at ht

theorem atom_plus (h : IsStarProjection F) (hr : F.rank = 1) : Atom (plus F) := by
  refine ⟨plus_proj h,plus_state h hr,fun X => ?_⟩
  rw [← fromBlocks_toBlocks X]
  simp only [plus,fromBlocks_multiply,mul_zero,zero_mul,add_zero,pure_compress h hr,
    fromBlocks_smul,smul_zero]
  simp [mean,fromBlocks_multiply,trace,Fintype.sum_sum_type]

def blockR (i j : d) (V : Op (d × d)) : Op d := of fun b c => V (i,b) (j,c)

def slice (F : Op d) : Op (d × d) →ₗ[ℂ] Op d where
  toFun V := of fun i j => mean F (blockR i j V)
  map_add' V W := by
    ext i j
    rw [Matrix.add_apply,of_apply,of_apply,of_apply,← mean_add]
    rfl
  map_smul' z V := by
    ext i j
    rw [RingHom.id_apply,Matrix.smul_apply,of_apply,of_apply,smul_eq_mul,← mean_smul]
    rfl

theorem slice_corner (h : Atom F) (V : Op (d × d)) :
    slice F V ⊗ₖ F = right F * V * right F := by
  ext ⟨i,b⟩ ⟨j,c⟩
  have he : blockR i j (right F * V * right F) = F * blockR i j V * F := by
    ext u v
    simp [blockR,right_app,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [h.compress] at he
  exact (congrFun (congrFun he b) c).symm

theorem right_proj (h : IsStarProjection F) : IsStarProjection (right F) :=
  ⟨by rw [IsIdempotentElem,← map_mul,h.isIdempotentElem.eq],
   by rw [IsSelfAdjoint,← map_star,h.isSelfAdjoint.star_eq]⟩

theorem slice_norm (h : Atom F) (V : Op (d × d)) : ‖slice F V‖ ≤ ‖V‖ := by
  rw [← norm_corner h.proj h.ne,slice_corner h]
  exact compress_norm (right_proj h.proj) _

theorem slice_star (h : Atom F) (V : Op (d × d)) : slice F (star V) = star (slice F V) := by
  apply corner_injective h.proj h.ne
  rw [map_star (corner h.proj)]
  change slice F (star V) ⊗ₖ F = star (slice F V ⊗ₖ F)
  rw [slice_corner h,slice_corner h,star_mul,star_mul,(right_proj h.proj).isSelfAdjoint.star_eq,mul_assoc]

theorem bimodule (h : Atom F) (X Y : Op d) (V : Op (d × d)) :
    slice F (left X * V * left Y) = X * slice F V * Y := by
  apply corner_injective h.proj h.ne
  change slice F _ ⊗ₖ F = (X * slice F V * Y) ⊗ₖ F
  have he (A : Op d) : Commute (right F) (left A) := tensor_comm (Commute.one_left _) _
  have hh : (X * slice F V * Y) ⊗ₖ F = left X * (slice F V ⊗ₖ F) * left Y := by
    rw [left_app,left_app,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
  rw [hh,slice_corner h,slice_corner h,← mul_assoc,← mul_assoc,(he X).eq,
    mul_assoc _ (left Y),← (he Y).eq]
  simp only [mul_assoc]

theorem slice_left (h : Atom F) (X : Op d) : slice F (left X) = X := by
  apply corner_injective h.proj h.ne
  change slice F _ ⊗ₖ F = X ⊗ₖ F
  rw [slice_corner h,right_app,left_app,← mul_kronecker_mul,← mul_kronecker_mul,
    one_mul,mul_one,mul_one,h.proj.isIdempotentElem.eq]

end Soft
end Kitaev
