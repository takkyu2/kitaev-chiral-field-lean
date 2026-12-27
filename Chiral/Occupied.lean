module

public import Chiral.Mass

/-!
# Hermitian rank-one negative spectral line on the oriented torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Bloch
open Real

variable {x y κ : ℝ} {z w : ℂ}

theorem occupied_star (x y κ : ℝ) (z w : ℂ) :
    star (occupied x y κ z w) = occupied x y κ z w := by
  rw [occupied,star_smul,star_sub,star_one,star_smul,symbol_star]
  simp

theorem symbol_eigen (hd : 0 < delta x y κ z w) :
    symbol x y κ z w * occupied x y κ z w = -(delta x y κ z w : ℂ) • occupied x y κ z w := by
  let a := (delta x y κ z w : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h : (deltaSq x y κ z w : ℂ) = a^2 := by
    unfold a
    rw [← Complex.ofReal_pow,delta_sq]; rfl
  have he : (delta x y κ z w : ℂ)⁻¹ • (deltaSq x y κ z w • (1 : Op (Fin 2))) =
      (delta x y κ z w : ℂ) • 1 := by
    rw [← Complex.coe_smul,smul_smul,h,sq,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  rw [occupied,Matrix.mul_smul,mul_sub,mul_one,Matrix.mul_smul,← sq,symbol_square,he,
    smul_comm (- (delta x y κ z w : ℂ)) (2:ℂ)⁻¹]
  congr 1
  rw [smul_sub,smul_smul,neg_mul,
    mul_inv_cancel₀ ha,neg_one_smul,neg_smul]
  abel

theorem occupied_sq (hd : 0 < delta x y κ z w) :
    occupied x y κ z w * occupied x y κ z w = occupied x y κ z w := by
  conv_lhs => lhs; unfold occupied
  rw [Matrix.smul_mul,sub_mul,one_mul,Matrix.smul_mul,symbol_eigen hd,smul_smul,mul_neg,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'),neg_one_smul,sub_neg_eq_add,
    ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem occupied_trace (x y κ : ℝ) (z w : ℂ) :
    Matrix.trace (occupied x y κ z w) = 1 := by
  simp [occupied,trace,Fin.sum_univ_two,symbol]
  ring

theorem occupied_formula (x y κ : ℝ) (z w : ℂ) :
    occupied x y κ z w 1 0 =
    -((2:ℂ)⁻¹) * ((delta x y κ z w : ℂ)⁻¹ * star (Complex.I * f x y z w)) := by
  simp only [occupied,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,symbol]
  simp

theorem occupied_north (hd : 0 < delta x y κ z w) :
    occupied x y κ z w = north ↔ f x y z w = 0 ∧ κ*S z w < 0 := by
  have ha : (delta x y κ z w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  constructor
  · intro h
    have hh := symbol_eigen hd
    rw [h] at hh
    have hf := congrArg (fun A : Op (Fin 2) => A 1 0) hh
    have hm := congrArg (fun A : Op (Fin 2) => (A 0 0).re) hh
    simp [north,symbol,Matrix.mul_apply,Fin.sum_univ_two] at hf hm
    refine ⟨?_, by linarith⟩
    simpa using hf
  rintro ⟨hf,hs⟩
  have he : delta x y κ z w = -(2*κ*S z w) := by
    rw [delta,deltaSq,hf,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
      Real.sqrt_sq_eq_abs,abs_of_neg (by linarith)]
  have hh : (↑(2*κ*S z w : ℝ) : ℂ) = -(delta x y κ z w : ℂ) := by rw [he]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [occupied,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,symbol,north,hf,hh]
    <;> simp [ha]; field_simp; ring

end Bloch
end Kitaev
