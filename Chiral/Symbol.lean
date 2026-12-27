module

public import Chiral.Generator

/-!
# Exact two-sublattice symbol and the sign of the oriented mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

open Matter

def reduced (x y κ : ℝ) (z w : ℂ) := (256:ℝ)⁻¹ * deltaSq x y κ z w

def bondSymbol (z : ℂ) : Op (Fin 2) := !![0,Complex.I*z;star (Complex.I*z),0]

theorem bond_mul (z w : ℂ) :
    bondSymbol z * bondSymbol w = !![z*star w,0;0,star z*w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bondSymbol,Matrix.mul_apply,Fin.sum_univ_two,star_mul]
  · linear_combination -z * conj w * Complex.I_sq
  linear_combination -conj z * w * Complex.I_sq

theorem oriented (z w : ℂ) :
    current (bondSymbol z) (bondSymbol w) (bondSymbol 1) =
      !![↑(2*S z w : ℝ),0;0,-↑(2*S z w : ℝ)] := by
  unfold current loop
  rw [bond_mul,bond_mul,bond_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [star_eq_conjTranspose,conjTranspose_apply]
  all_goals apply Complex.ext <;>
    simp [S,Complex.mul_re,Complex.mul_im]; ring

theorem generator_symbol (x y κ : ℝ) (z w : ℂ) :
    bondSymbol 1 + x • bondSymbol z + y • bondSymbol w +
      κ • current (bondSymbol z) (bondSymbol w) (bondSymbol 1) =
      symbol x y κ z w := by
  rw [oriented]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol,bondSymbol,f,Complex.real_smul] <;> ring

theorem symbol_star (x y κ : ℝ) (z w : ℂ) :
    star (symbol x y κ z w) = symbol x y κ z w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol]

theorem symbol_square (x y κ : ℝ) (z w : ℂ) :
    (symbol x y κ z w)^2 = (deltaSq x y κ z w) • (1 : Op (Fin 2)) := by
  have he : (Complex.I*f x y z w)*star (Complex.I*f x y z w) =
      (↑(‖f x y z w‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,
      Complex.norm_I,one_mul]
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [symbol,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.one_apply,
      Complex.real_smul,deltaSq] <;> norm_num
  all_goals norm_num at he
  all_goals first | ring1 | linear_combination he

variable {x y κ : ℝ} {z w : ℂ}

theorem f_bound (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖f x y z w‖ ≤ 4 := by
  have h := norm_add_le (1:ℂ) (x*z)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.pos,hz,mul_one] at h
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.pos]
  linarith [hx.2,hy.2]

theorem S_bound (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : |S z w| ≤ 3 := by
  have h := Complex.abs_im_le_norm (w*star z)
  rw [norm_mul,norm_star,hw,hz,one_mul] at h
  refine le_trans (abs_add_le _ _) ?_
  linarith [abs_sub z.im w.im,Complex.abs_im_le_norm z,Complex.abs_im_le_norm w]

theorem reduced_bounds (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖f x y z w‖^2 ≤ 256 * reduced x y κ z w ∧ reduced x y κ z w ≤ 1 := by
  have hc : |2*κ*S z w| ≤ 6 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
      (S_bound hz hw) (abs_nonneg _) (by norm_num)) (by norm_num)
  unfold reduced deltaSq
  constructor
  · linarith only [sq_nonneg (2*κ*S z w)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at ht
  linarith only [ht,pow_le_pow_left₀ (norm_nonneg _) (f_bound hx hy hz hw) 2]

end Bloch
end Kitaev
