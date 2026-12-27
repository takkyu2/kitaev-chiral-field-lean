module

public import Chiral.Selected

/-!
# Compression back to the physical spin summand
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

def topLeft : Op (d ⊕ d) →ₗ[ℂ] Op d where
  toFun A := of fun i j => A (.inl i) (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype d] [DecidableEq d] in
theorem top_plus (X : Op d) : topLeft (plus X) = X := rfl
omit [Fintype d] [DecidableEq d] in
theorem top_both (X : Op d) : topLeft (both X) = X := rfl

theorem top_extend {U : Op d} (hu : U ∈ unitary (Op d)) (X : Op d) : topLeft (extend hu X) = X := rfl

omit [Fintype d] [DecidableEq d] in
theorem top_star (A : Op (d ⊕ d)) : topLeft (star A) = star (topLeft A) := rfl

theorem top_compress (A : Op (d ⊕ d)) (X Y : Op d) :
    plus (X * topLeft A * Y) = plus X * A * plus Y := by
  rw [← fromBlocks_toBlocks A]
  simp only [plus,fromBlocks_multiply,zero_mul,mul_zero,add_zero]
  rfl

theorem top_module (A : Op (d ⊕ d)) (X Y : Op d) :
    topLeft (both X * A * both Y) = X * topLeft A * Y := by
  rw [← fromBlocks_toBlocks A]
  simp only [both,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero]
  rfl

theorem top_norm (A : Op (d ⊕ d)) : ‖topLeft A‖ ≤ ‖A‖ := by
  have he := top_compress A 1 1
  rw [one_mul,mul_one] at he
  rw [← norm_plus,he]
  exact compress_norm (plus_proj (show IsStarProjection (1:Op d) from
    ⟨by simp [IsIdempotentElem],by simp [IsSelfAdjoint]⟩)) _

theorem top_tensor (h : Atom (plus F)) (X Y : Op d) (T : Op (Duplex d)) :
    couple (X * topLeft (slice (plus F) T) * Y) F = couple X F * T * couple Y F := by
  rw [couple,top_compress,sandwich h]
  rfl

omit [DecidableEq n] in
theorem top_sector (C : n → Op d) {Z : Op d} {A : Op (d ⊕ d)}
    (h : Atom (plus F)) (hc : ∀ i, Commute (C i) Z)
    (hz : Z.IsHermitian) (ha : both Z * A * both Z = A) (G : Op n) :
    Z * topLeft (filter (gamma C) (Swap.grade d) (plus F) G A) * Z =
      topLeft (filter (gamma C) (Swap.grade d) (plus F) G A) := by
  have ht : Commute (left (both Z)) (mix (copyC C) (copyD C) G) :=
    (mix_even _ _ _ _ 0 (fun i => cross_zero.mpr (copyC_comm hz hc i).symm)
      (fun i => cross_zero.mpr (copyD_comm _ _ i).symm)).symm
  have hl : Commute (left (both Z)) (rotate (copyC C) (copyD C) G) :=
    (ht.smul_right _).exp_right
  have hh : star (left (both Z)) = left (both Z) := by
    rw [← map_star,star_eq_conjTranspose,both,fromBlocks_conjTranspose,hz.eq,conjTranspose_zero]
  have hr : Commute (left (both Z)) (star (rotate (copyC C) (copyD C) G)) := by
    have he := congrArg star hl.eq
    rwa [star_mul,star_mul,hh,eq_comm] at he
  rw [← top_module]
  change topLeft (both Z * channel (plus F) (rotate (copyC C) (copyD C) G) A * both Z) = _
  rw [← channel_module h hl hr,ha]
  rfl

end Soft
end Kitaev
