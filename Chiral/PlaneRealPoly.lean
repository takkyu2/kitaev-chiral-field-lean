module

public import Chiral.PlaneDisk

/-!
# Real approximating polynomials and stability under the mass perturbation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}


theorem real_mask (hu : 0 < u) (he : 0 < ε) :
    ∃ (m : ℕ) (a : ℕ → ℂ), (∀ j, star (a j) = a j) ∧
    ∀ x : ℝ, |x| ≤ 10 → ‖(Shell.mask (2*u) x:ℂ)-polyAt a m x‖ ≤ ε := by
  obtain ⟨C,hC⟩ := mask_cost_exists (by decide : 0 < 1)
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε/(2*u))
  have hp : 0 < m := by
    exact_mod_cast (lt_of_le_of_lt (by have := hC.pos; positivity) hm : (0:ℝ) < m)
  have hb : C/(2*u*m)^1 ≤ ε := by
    rw [pow_one,mul_comm]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ he).mp ((div_lt_iff₀ (by positivity : 0 < 2*u)).mp hm)
    linarith
  obtain ⟨a,ha⟩ := (hC.poly (2*u) (by positivity) m hp hp).mono hb
  refine ⟨m,fun i => ((a i).re:ℂ),by simp,fun x hx => ?_⟩
  have ht : polyAt (fun i => ((a i).re:ℂ)) m x = ((polyAt a m x).re:ℂ) := by
    simp [polyAt,Complex.re_sum,← Complex.ofReal_pow]
  rw [ht,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [Complex.sub_re,Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans (ha x hx)

theorem matrix_shift (g : Gauge L) (x y κ : ℝ) :
    ‖matrix g x y κ - matrix g x y 0‖ ≤ |κ| * 6 := by
  simp only [matrix,Matter.generator,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mass_norm (shift_unit _ _) (shift_unit _ _)) (abs_nonneg _)

def powerFee : ℕ → ℝ
  | 0 => 0
  | n+1 => powerFee n*10+10^n*6

theorem power_shift (g : Gauge L) (hx : Near x) (hy : Near y) (hm : |κ| ≤ 1) (n : ℕ) :
    ‖matrix g x y κ^n-matrix g x y 0^n‖ ≤ |κ| * powerFee n := by
  induction n with
  | zero => simp [powerFee]
  | succ n ih =>
    let A := matrix g x y κ
    let B := matrix g x y 0
    have ha := matrix_bounded hx hy hm g
    have hb : ‖B^n‖ ≤ 10^n := (norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (matrix_bounded hx hy (by norm_num : |(0:ℝ)| ≤ 1) g) _)
    change ‖A^(n+1)-B^(n+1)‖ ≤ _
    rw [show A^(n+1)-B^(n+1) = (A^n-B^n)*A+B^n*(A-B) by rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _)
      ((norm_nonneg _).trans ih))) ((norm_mul_le _ _).trans (mul_le_mul hb
      (matrix_shift _ _ _ _) (norm_nonneg _) (by positivity)))).trans_eq
    rw [powerFee]; ring

end PlaneSpin
end Kitaev
