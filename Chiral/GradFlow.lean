module

public import Chiral.Oscillation

/-!
# Exact intertwining of graded differences under a partial exchange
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

def direction (X : Op d) (e : Bit) : Op d →ₗ[ℂ] Op d where
  toFun A := grad A e X
  map_add' A B := by rw [grad_def,grad_def,grad_def,add_mul,mul_add,smul_add,add_sub_add_comm]
  map_smul' z A := by rw [RingHom.id_apply,grad_def,grad_def,Matrix.mul_smul,Matrix.smul_mul,
    smul_comm (sign₂ e),smul_sub]

theorem direction_apply (X : Op d) (e : Bit) (A : Op d) : direction X e A = grad A e X := rfl

def evenPart (B : Op n) := (2:ℂ)⁻¹ • (B + (star B)ᵀ)

omit [DecidableEq n] in
theorem dir_row (h : Pair C D) (hx : ∀ j, Cross (D j) X e) (B : Op n) (i : n) :
    direction X e ((2:ℂ)⁻¹ • (row (spinor C D) B i + star (row (spinor C D) B i))) =
      row (fun j => grad (C j) e X) (evenPart B) i := by
  have hh (j : n) : direction X e (D j) = 0 := grad_zero.mpr (hx j)
  simp only [Majorana.row,spinor,star_sum,star_smul,star_add,fun j => (h.left j).herm.star_eq,
    fun j => (h.right j).herm.star_eq,map_smul,map_add,map_sum,hh,smul_zero,add_zero,evenPart,
    Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.star_apply,smul_eq_mul,
    mul_smul,add_smul,Finset.sum_add_distrib,← Finset.smul_sum,direction_apply]

def masker (G : Op n) := evenPart (phaseRun G (-(Real.pi/2)))
def rotate (C D : n → Op d) (G : Op n) := flow (mix C D G) (Real.pi/2)

theorem direction_rot (h : Pair C D) (hg : star G = G) (hs : Gᵀ = G)
    (hx : ∀ j, Cross (D j) X e) (i : n) :
    direction X e (dress (star (rotate C D G)) (C i)) =
      row (fun j => grad (C j) e X) (masker G) i := by
  have hq : C i = (2:ℂ)⁻¹ • (spinor C D i + star (spinor C D i)) := by
    rw [spinor_re h,two_smul,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  have he := mix_flow_row h hg hs (-(Real.pi/2)) 1 i
  rw [show row (spinor C D) 1 i = spinor C D i by simp [Majorana.row,Matrix.one_apply,ite_smul],
    one_mul] at he
  conv_lhs => rw [rotate,flow_star (mix_star h hg hs),hq,dress_smul,dress_add,← Matter.dress_star,he]
  exact dir_row h hx _ _

theorem grad_rot (h : Pair C D) (hg : star G = G) (hs : Gᵀ = G)
    (hx : ∀ j, Cross (D j) X e) (i : n) :
    grad (C i) e (dress (rotate C D G) X) =
      dress (rotate C D G) (row (fun j => grad (C j) e X) (masker G) i) := by
  have hu : rotate C D G ∈ unitary _ := flow_unit (mix_star h hg hs) _
  rw [← direction_rot h hg hs hx,direction_apply,grad_def,grad_def,push_left hu,push_right hu,
    dress_sub,dress_smul]

def filter (C : n → Op d) (J F : Op d) (G : Op n) := channel F (rotate (first C) (second C J) G)

theorem Fibre.grad_filter (h : Fibre C J Z F) (hg : star G = G) (hs : Gᵀ = G) (hx : Cross J X e)
    (i : n) : grad (C i) e (filter C J F G X) =
      row (fun j => filter C J F G (grad (C j) e X)) (masker G) i := by
  let W := rotate (first C) (second C J) G
  have he := grad_rot h.pair hg hs (second_cross hx C) i
  have hl (j : n) : grad (first C j) e (left X) = left (grad (C j) e X) := by
    rw [first,grad_def,grad_def,map_sub,map_mul,map_smul,map_mul]
  have hr : row (fun j => grad (first C j) e (left X)) (masker G) i =
      left (row (fun j => grad (C j) e X) (masker G) i) := by
    simp only [Majorana.row,hl,map_sum,map_smul]
  rw [hr] at he
  have hu := congrArg (slice F) he
  rw [grad_def,first,map_sub,map_smul,slice_mul h.atom,mul_slice h.atom] at hu
  change grad (C i) e (filter C J F G X) =
    filter C J F G (row (fun j => grad (C j) e X) (masker G) i) at hu
  rw [hu]
  simp only [Majorana.row,map_sum,map_smul]

end Soft
end Kitaev
