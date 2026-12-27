module

public import Chiral.Marked

/-!
# Finite nuclear decompositions under contractions of the output
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B G : Op n}
variable {u v w : n → ℂ} {Q : (n → ℂ) → Prop} {a b c t h r : ℝ}
variable {K J M N : ℕ}

omit [DecidableEq n] in
theorem length_norm (u : n → ℂ) :
    length u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem length_left (hg : ‖G‖ ≤ 1) (u : n → ℂ) : length (G *ᵥ u) ≤ length u := by
  rw [length_norm,length_norm]
  exact (Matrix.l2_opNorm_mulVec G (WithLp.toLp 2 u)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hg)

omit [DecidableEq n] in
theorem left_rank (G : Op n) (u v : n → ℂ) : G * rankTerm u v = rankTerm (G *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply,rankTerm,of_apply,mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem Nuclear.left (h : Nuclear B b) (hg : ‖G‖ ≤ 1) : Nuclear (G*B) b := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | single u v =>
    rw [left_rank]
    exact (Nuclear.single _ _).raise (mul_le_mul_of_nonneg_right (length_left hg u) (length_nonneg _))
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | raise _ he ha => exact ha.raise he

theorem Leading.left (h : Leading Q B b) (hg : ‖G‖ ≤ 1) : Leading Q (G*B) b := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | single u v hv =>
    rw [left_rank]
    exact (Leading.single _ _ hv).raise (mul_le_mul_of_nonneg_right (length_left hg u) (length_nonneg _))
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | raise _ he ha => exact ha.raise he

omit [DecidableEq n] in
theorem length_mono (h : ∀ i, ‖u i‖ ≤ ‖v i‖ * b) (hb : 0 ≤ b) :
    length u ≤ length v*b := by
  have hh : length u ^ 2 ≤ (length v*b)^2 := by
    rw [mul_pow,length_sq,length_sq,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_pow]; gcongr; exact h i
  nlinarith only [hh,length_nonneg u, mul_nonneg (length_nonneg v) hb]

omit [DecidableEq n] in
theorem length_scaled (hb : 0 ≤ b) (h : ∀ i, ‖u i‖ ≤ ‖v i‖ * b) (hv : length v ≤ a) :
    length u ≤ a*b := (length_mono h hb).trans (mul_le_mul_of_nonneg_right hv hb)

omit [DecidableEq n] in
theorem length_bound (hb : 0 ≤ b) (h : ∑ i, ‖u i‖^2 ≤ b^2) : length u ≤ b :=
  (Real.sqrt_le_iff.mpr ⟨hb,h⟩)

end Soft
end Kitaev
