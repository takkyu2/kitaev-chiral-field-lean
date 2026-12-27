module

public import Chiral.Envelope

/-!
# Equal-width interaction layers on a finite torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

def blockPart (p : Cell L) (B : ℕ) (X : Obs L) : ℕ → Obs L
  | 0 => Propagation.cut (p,false) B X
  | j+1 => Propagation.cut (p,false) ((j+2)*B) X - Propagation.cut (p,false) ((j+1)*B) X

theorem block_sum (p : Cell L) (hB : 0 < B) (X : Obs L) :
    ∑ k ∈ Finset.range (L+1), blockPart p B X k = X := by
  rw [Finset.sum_range_succ']
  simp only [blockPart]
  rw [Finset.sum_range_sub (fun j => Propagation.cut (p,false) ((j+1)*B) X),
    Nat.zero_add,one_mul,sub_add_cancel]
  exact (cut_spec _ _ _).2.1 (all_local _ _ ((Nat.le_succ L).trans (Nat.le_mul_of_pos_right _ hB)))

theorem block_le (p : Cell L) (B : ℕ) (X : Obs L) (k : ℕ) :
    ‖blockPart p B X (k+1)‖ ≤ ‖loss (p,false) ((k+1)*B) X‖ := by
  have hh : Local (p,false) ((k+2)*B) (Propagation.cut (p,false) ((k+1)*B) X) :=
    widen (cut_spec _ _ _).1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have he := (cut_spec (p,false) ((k+2)*B) (X - Propagation.cut (p,false) ((k+1)*B) X)).2.2.1
  rw [map_sub,(cut_spec _ _ _).2.1 hh] at he
  exact he

def price (m k : ℕ) (a : ℝ) := 2^m*a/((k:ℝ)+1)^m

theorem Envelope.block (h : Envelope p m X a B) (hB : 0 < B) (k : ℕ) :
    Piece (p,false) ((k+1)*B) (blockPart p B X k) (price m k a) := by
  have := h.nn
  cases k with
  | zero =>
    rw [zero_add,one_mul,blockPart]
    refine ⟨(cut_spec _ _ _).1,((cut_spec _ _ _).2.2.1.trans h.norm).trans ?_⟩
    simp only [price,Nat.cast_zero,zero_add,one_pow,div_one]
    exact le_mul_of_one_le_left this (one_le_pow₀ (by norm_num))
  | succ k =>
    refine ⟨(cut_spec _ _ _).1.sub (widen (cut_spec _ _ _).1
      (Nat.mul_le_mul_right _ (Nat.le_succ _))),?_⟩
    have ht := h.tail ((k+1)*B)
    push_cast at ht
    rw [price,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (B:ℝ)^m)
    rw [mul_assoc,← mul_pow,mul_assoc (2^m)]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^m))
    rw [mul_left_comm,← mul_pow]
    have hu : (↑(k+1)+1 : ℝ)*B ≤ 2*(((k:ℝ)+1)*B+1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) B]
    exact mul_le_mul (block_le _ _ _ _) (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
      (norm_nonneg _)

end Scale
end Kitaev
