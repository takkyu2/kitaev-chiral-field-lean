module

public import Chiral.BellTail

/-!
# Selecting the time width and the upper spectral cutoff at a given distance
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

def width (v r : ℝ) := r / (8*(1+v^2))
def ceiling (r : ℝ) := exp (r/4)
def exponent (v g : ℝ) := min (1/4) (g^2 / (16*(1+v^2)))

theorem width_pos (v : ℝ) (hr : 0 < r) : 0 < width v r := by unfold width; positivity
theorem ceiling_pos (r : ℝ) : 0 < ceiling r := exp_pos _
theorem exponent_pos (v : ℝ) (hg : 0 < g) : 0 < exponent v g := by unfold exponent; positivity

theorem ceiling_bound (v g : ℝ) (hr : 0 ≤ r) :
    (ceiling r)⁻¹ ≤ exp (-(exponent v g*r)) := by
  rw [ceiling,← exp_neg,exp_le_exp,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans_eq (by ring)

theorem tail_bound (v g : ℝ) (hr : 0 ≤ r) :
    tail (width v r) g ≤ 2 * exp (-(exponent v g*r)) := by
  unfold tail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hr).trans_eq
  rw [width]
  field_simp
  ring

theorem light_rate (v : ℝ) (hr : 0 ≤ r) :
    width v r + 2*width v r*v^2 ≤ r/4 := by
  rw [width]
  field_simp
  linarith

theorem speed_bound (v : ℝ) (hg : 0 ≤ g) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1+width v r) * (2*s * exp (2*width v r*v^2-r) * (ceiling r+g)) ≤
      2*s * (1+g) * exp (-(exponent v g*r)) := by
  have ha : 1 + width v r ≤ exp (width v r) := by rw [add_comm]; exact add_one_le_exp _
  have hu : ceiling r+g ≤ (1+g) * exp (r/4) := by
    rw [add_mul,one_mul]
    exact add_le_add_right (le_mul_of_one_le_right hg (one_le_exp_iff.mpr (by positivity))) _
  apply (mul_le_mul ha (mul_le_mul_of_nonneg_left hu (by positivity))
    (by have := ceiling_pos r; positivity) (by positivity)).trans
  rw [show ∀ a b c : ℝ, a * (2*s * b * ((1+g) * c)) =
    2*s * (1+g) * (a*b*c) by intros; ring,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have he : exponent v g * r ≤ (1/4)*r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr
  linarith [light_rate v hr]

end Thermal
end Kitaev
