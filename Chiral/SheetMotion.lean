module

public import Chiral.Explicit
public import Chiral.GridBound
public import Chiral.PlaneSample

/-!
# Motion of a two-band projector with only one denominator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}


def shiftSize (x y κ a b τ : ℝ) := |x-a|+|y-b|+|κ-τ|

theorem shift_nn (x y κ a b τ : ℝ) : 0 ≤ shiftSize x y κ a b τ := by
  unfold shiftSize; positivity

theorem shift_xy (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖f x y z w - f a b z w‖ ≤ |x-a|+|y-b| := by
  have he : f x y z w - f a b z w = ((x-a:ℝ):ℂ)*z+((y-b:ℝ):ℂ)*w := by
    unfold f; push_cast; ring
  rw [he]
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_mul,hz,hw,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]

theorem shift_mass (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |2*κ*S z w-2*τ*S z w| ≤ 6*|κ-τ| := by
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left (S_bound hz hw) (abs_nonneg (κ-τ))]

theorem shift_delta (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |Bloch.delta x y κ z w - Bloch.delta a b τ z w| ≤ 6 * shiftSize x y κ a b τ := by
  rw [delta_norm,delta_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [radiusPair,Complex.sub_re,Complex.sub_im,shiftSize]
  linarith only [(abs_norm_sub_norm_le _ _).trans (shift_xy (x := x) (y := y) (a := a) (b := b) hz hw),
    shift_mass (κ := κ) (τ := τ) hz hw,abs_nonneg (x-a),abs_nonneg (y-b)]

theorem symbol_at (i j : Fin 2) :
    ‖symbol x y κ z w i j‖ ≤ Bloch.delta x y κ z w := by
  have hp := Complex.abs_re_le_norm (radiusPair x y κ z w)
  have hq := Complex.abs_im_le_norm (radiusPair x y κ z w)
  rw [delta_norm]
  simp [radiusPair] at hp hq
  fin_cases i <;> fin_cases j <;>
    simp [symbol,Real.norm_eq_abs] <;> first | exact hp | exact hq

theorem shift_symbol (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i j : Fin 2) :
    ‖symbol x y κ z w i j-symbol a b τ z w i j‖ ≤ 6*shiftSize x y κ a b τ := by
  have hf : ‖Complex.I*f x y z w - Complex.I*f a b z w‖ ≤ 6*shiftSize x y κ a b τ := by
    rw [← mul_sub,norm_mul,Complex.norm_I,one_mul]
    unfold shiftSize
    linarith only [shift_xy (x := x) (y := y) (a := a) (b := b) hz hw,
      abs_nonneg (x-a),abs_nonneg (y-b),abs_nonneg (κ-τ)]
  have hg : ‖((2*κ*S z w:ℝ):ℂ)-((2*τ*S z w:ℝ):ℂ)‖ ≤ 6*shiftSize x y κ a b τ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    unfold shiftSize
    linarith only [shift_mass (κ := κ) (τ := τ) hz hw,abs_nonneg (x-a),abs_nonneg (y-b)]
  fin_cases i <;> fin_cases j
  · exact hg
  · exact hf
  · change ‖star _-star _‖ ≤ _
    rw [← star_sub,norm_star]; exact hf
  change ‖-_ - -_‖ ≤ _
  rw [neg_sub_neg,norm_sub_rev]; exact hg


theorem unit_component {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hz : ‖z‖ ≤ s) (hw : ‖w‖ ≤ t) :
    ‖(s:ℂ)⁻¹*z-(t:ℂ)⁻¹*w‖ ≤ 2 ∧
    s*‖(s:ℂ)⁻¹*z-(t:ℂ)⁻¹*w‖ ≤ ‖z-w‖+|s-t| := by
  have hb : ‖(t:ℂ)⁻¹*w‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,inv_mul_le_iff₀ ht,mul_one]
    exact hw
  have ha : ‖(s:ℂ)⁻¹*z‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_one]
    exact hz
  constructor
  · exact (norm_sub_le _ _).trans (by linarith)
  have he : (s:ℂ)*((s:ℂ)⁻¹*z-(t:ℂ)⁻¹*w) =
      z-w-((s-t:ℝ):ℂ)*((t:ℂ)⁻¹*w) := by
    push_cast
    field_simp
    ring
  conv_lhs => lhs; rw [← abs_of_pos hs,← Real.norm_eq_abs,← Complex.norm_real]
  rw [← norm_mul,he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hb)

theorem occupied_motion (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (ha : Near a) (hb : Near b) (ht : τ ≠ 0)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i j : Fin 2) :
    let e := ‖(occupied x y κ z w - occupied a b τ z w) i j‖
    e ≤ 2 ∧ Bloch.delta x y κ z w * e ≤ 6 * shiftSize x y κ a b τ := by
  have hh := unit_component (delta_pos hx hy hk hz hw) (delta_pos ha hb ht hz hw)
    (symbol_at i j) (symbol_at i j)
  dsimp only
  rw [occupied,occupied,← smul_sub,sub_sub_sub_cancel_left,Matrix.smul_apply,smul_eq_mul,norm_mul,
    norm_inv,Complex.norm_ofNat,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
    smul_eq_mul,norm_sub_rev]
  constructor
  · linarith [hh.1]
  linarith only [hh.2,shift_symbol (x := x) (y := y) (κ := κ) (a := a) (b := b) (τ := τ) hz hw i j,
    shift_delta (x := x) (y := y) (κ := κ) (a := a) (b := b) (τ := τ) hz hw]

end PlaneSpin
end Kitaev
