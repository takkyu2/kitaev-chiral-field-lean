module

public import Chiral.Pockets

/-!
# Putting together the two cones and the two sublattices
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

def atlas (k : Gauge L) (x y κ t : ℝ) (p : Cell L) (s : ℕ) :=
  twice (rd (fun j => disk t (bandHalf k x y κ j))) * star (twice (orbital k)) * pad p s

theorem atlas_apply (k : Gauge L) (x y κ t : ℝ) (p : Cell L) (s : ℕ) (i j : Pin L) :
    atlas k x y κ t p s i j =
    if hot k x y κ t i ∧ j ∈ pins p s ∧ color j = color i then
      star (orbital k (Patch.cell j) (Patch.cell i)) else 0 := by
  rw [atlas,double_diag,rd,pad,rd,mul_diagonal,diagonal_mul,Matrix.star_apply]
  simp only [mem_pins]
  cases i <;> cases j <;>
    simp only [FluxBound.twice,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      disk,near,hot,color,Patch.cell,Sum.elim_inl,Sum.elim_inr,id_eq,Matrix.zero_apply]
  all_goals split_ifs <;> simp_all [apply_ite]

theorem atlas_eq (k : Gauge L) (x y κ t x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) :
    atlas k x y κ t p s =
      ∑ a, ∑ b, pocket k x y κ t x₀ y₀ p s a b := by
  ext i j
  simp only [Matrix.sum_apply,pocket,of_apply]
  rw [Finset.sum_eq_single (label k x₀ y₀ i),Finset.sum_eq_single (color i)]
  · simp only [atlas_apply,and_true]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  simp

theorem atlas_packed (hx : Near x) (hy : Near y) (hx₀ : Near x₀) (hy₀ : Near y₀)
    (he : |x₀-x|+|y₀-y| ≤ ε) (ht : 0 < t) (hu : t ≤ 1) (hL : 1 ≤ L*t)
    (hs : variation s t ε ≤ 1/2) (k : Gauge L) (κ : ℝ) (p : Cell L) :
    Packed (WaveTest k x₀ y₀ p s) (atlas k x y κ t p s)
      (4*mainCost s t) (6*variation s t ε*(4*mainCost s t)) := by
  have hh := one_pocket hx hy hx₀ hy₀ he ht hu hL hs k κ p
  rw [atlas_eq k x y κ t x₀ y₀ p s]
  simp only [Fintype.sum_bool]
  apply (((hh true true).add (hh true false)).add ((hh false true).add (hh false false))).raise <;>
    exact le_of_eq (by ring)

end Soft
end Kitaev
