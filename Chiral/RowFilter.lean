module

public import Chiral.FirstThree
public import Chiral.SmoothCut

/-!
# Multipliers with distinct bounds on internal, separated and far transitions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

variable {i j : Idx d}

omit [DecidableEq d] in
theorem spectral_mul (F : Frame d) (w : Idx d → ℝ) (i : Idx d) :
    spectral F w * pure (F i) = w i • pure (F i) := by
  simp [spectral,Finset.sum_mul,Matrix.smul_mul,pure_times,smul_ite]

theorem row_sum (F : Frame d) (X : Op d) (i : Idx d) :
    pure (F i) * X = ∑ j, pure (F i) * X * pure (F j) := by
  rw [← Finset.mul_sum,sum_pure,mul_one]

theorem row_piece (F : Frame d) (X : Op d) (i : Idx d)
    {w : Idx d → ℝ} (hs : 0 ≤ s) (h : ∀ i, |w i| ≤ s) :
    ‖pure (F i) * X * spectral F w‖ ≤ ‖X‖ * s := by
  apply (norm_mul_le _ _).trans
  apply mul_le_mul _ (spectral_le _ hs h) (norm_nonneg _) (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) (Swap.proj_norm (pure_proj F i))

theorem row_bound (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hi : i.val < 3) (hu : 0 < u) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (hm : ∀ x, |f x| ≤ 1) (A : Op d)
    (hl : ∀ j : Idx d, ¬j.val < 3 → val H j - val H i ≤ u →
          |f (val H i - val H j)| ≤ t) :
    ‖pure (F i) * act H F f A‖ ≤ ‖band F*A*band F‖ + ‖A‖*t + ‖bracket H A‖*u⁻¹ := by
  let x := fun j : Idx d => val H i - val H j
  let w := fun j : Idx d => if j.val < 3 then f (x j) else 0
  let y := fun j : Idx d => if j.val < 3 then 0 else if -x j ≤ u then f (x j) else 0
  let z := fun j : Idx d => if j.val < 3 then 0 else if -x j ≤ u then 0 else f (x j) / x j
  let R := pure (F i)
  have hw := row_piece F (band F*A*band F) i (w := w) zero_le_one (by
    intro j; unfold w; split; exact hm _; simp)
  rw [mul_one] at hw
  have hy := row_piece F A i (w := y) ht (by
    intro j
    simp only [y,x,neg_sub]
    split
    · rwa [abs_zero]
    next hj =>
      split
      next h => exact hl j hj h
      rwa [abs_zero])
  have hz := row_piece F (bracket H A) i (w := z) (inv_nonneg.mpr hu.le) (by
    intro j
    unfold z
    split
    · rw [abs_zero]; positivity
    split
    · rw [abs_zero]; positivity
    next h =>
      have hx : u ≤ |x j| := le_trans (not_le.mp h).le (neg_le_abs _)
      rw [abs_div,div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (hm _)).trans (by simpa only [one_div] using one_div_le_one_div_of_le hu hx))
  have he : R * act H F f A = R * (band F*A*band F) * spectral F w +
      R * A * spectral F y + R * bracket H A * spectral F z := by
    rw [row_sum]
    conv_rhs =>
      rw [← mul_one (_ + _),← sum_pure F,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [R,add_mul,mul_assoc (pure _ * _) (spectral _ _),spectral_mul,
      Matrix.mul_smul,sandwich hh hf (block_r hh hf i) (block_l hf j),
      bracket_at (block_r hh hf i) (block_l hf j),smul_smul]
    rw [← mul_assoc _ _ (band F),← mul_assoc (pure _) (band F),mul_first,ite_eq_left hi,
      mul_assoc _ (band F),first_mul]
    unfold w y z
    split
    · simp [x]
    split
    · simp [x]
    next h =>
      have hn : x j ≠ 0 := fun he => h (by rw [he,neg_zero]; exact hu.le)
      rw [show val H i - val H j = x j from rfl,div_mul_cancel₀ _ hn]
      simp
  change ‖R * act H F f A‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hw hy)) hz)

end Thermal
end Kitaev
