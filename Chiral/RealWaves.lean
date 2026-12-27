module

public import Chiral.AngularError

/-!
# Real linear combinations of the physical Pauli legs
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana
open scoped MatrixOrder
variable {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
variable {U : n → Op d} {f k : n → ℝ} {A B C V W P : Op d}

def waveSum (U : n → Op d) (f : n → ℝ) := ∑ i, (f i:ℂ) • U i

omit [DecidableEq n] [DecidableEq d] [Fintype d] in
theorem wave_star (U : n → Op d) (f : n → ℝ) :
    star (waveSum U f) = waveSum (star U) f := by
  simp only [waveSum,star_sum,star_smul,Pi.star_apply,Complex.star_def,Complex.conj_ofReal]

omit [DecidableEq n] [DecidableEq d] [Fintype d] in
theorem wave_scale (U : n → Op d) (f : n → ℝ) (t : ℝ) :
    waveSum U (t • f) = (t:ℂ) • waveSum U f := by
  simp only [waveSum,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,smul_smul]

omit [DecidableEq n] [DecidableEq d] in
theorem wave_commute (h : ∀ i, Commute (U i) P) (f : n → ℝ) :
    Commute (waveSum U f) P := Commute.sum_left _ _ _ fun i _ => (h i).smul_left _

theorem wave_car (h : Legs U) (f : n → ℝ) (i : n) :
    star (waveSum U f) * U i + star (U i) * waveSum U f =
      (2 * (f i:ℂ)) • (1:Op d) := by
  rw [wave_star,waveSum,waveSum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [Pi.star_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_add,h.car,
    smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show (2:Op d) = (2:ℂ) • (1:Op d) by rw [two_smul,one_add_one_eq_two],
    smul_smul,mul_comm]

theorem waves_car (h : Legs U) (f k : n → ℝ) :
    star (waveSum U f) * waveSum U k + star (waveSum U k) * waveSum U f =
      (2 * (∑ i, (k i:ℂ) * f i)) • (1:Op d) := by
  rw [wave_star U k,waveSum.eq_def U k,waveSum.eq_def (star U) k,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  simp only [Pi.star_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_add,wave_car h,
    smul_smul,Finset.mul_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_left_comm])

theorem wave_product (h : Legs U) (f : n → ℝ) :
    star (waveSum U f) * waveSum U f = ((∑ i, (f i)^2 : ℝ):ℂ) • (1:Op d) := by
  apply smul_right_injective (Op d) (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  rw [two_smul,waves_car h,smul_smul]
  simp only [sq,Complex.ofReal_sum,Complex.ofReal_mul]

theorem wave_unit (h : Legs U) (hf : ∑ i, (f i)^2 = 1) :
    waveSum U f ∈ unitary (Op d) := by
  constructor
  · rw [wave_product h,hf,Complex.ofReal_one,one_smul]
  simpa only [← wave_star,star_star,hf,Complex.ofReal_one,one_smul] using wave_product h.dual f

omit [DecidableEq n] in
theorem normalizer (hn : ∃ i, f i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, ((t • f) i)^2 = 1 := by
  obtain ⟨j,hj⟩ := hn
  have he : 0 < ∑ i, (f i)^2 := Finset.sum_pos'
    (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  refine ⟨(Real.sqrt (∑ i, (f i)^2))⁻¹,by positivity,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,Real.sq_sqrt he.le,
    inv_mul_cancel₀ he.ne']

end Wick
end Kitaev
