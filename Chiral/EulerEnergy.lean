module

public import Chiral.AnalyticSteps

/-!
# Energy increase of skew Euler steps is quadratic
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

def SkewDiagonal (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) :=
  ∀ x, (inner ℂ (j (T x)) (j x)).re = 0

theorem skew_step (h : SkewDiagonal j T) (x : A) (s : ℝ) :
    ‖j (step T s x)‖^2 = s^2 * ‖j (T x)‖^2 + ‖j x‖^2 := by
  rw [step_apply,map_add,map_smul,norm_add_sq (𝕜 := ℂ),inner_smul_left,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [RCLike.re_to_complex,h x]

theorem euler_bound (h : SkewDiagonal j T) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hx : ∀ k : ℕ, ‖j ((T^k) (T x))‖ ≤ C^k * k.factorial * a)
    (hs : 0 ≤ s) (hn : (n:ℝ)*s*C ≤ 1/2) :
    ‖j ((step T s ^ n) x)‖^2 ≤ ‖j x‖^2 + (n:ℝ)*s^2*(2*a)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : (n:ℝ)*s*C ≤ 1/2 := le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (n:ℝ) ≤ ↑(n+1) by simp) hs) hc) hn
    rw [pow_succ' (step T s),mul_apply_eq_comp,skew_step h,step_iter,Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (step_bound hc ha hx hs hl) 2) (sq_nonneg _)) (ih hl)).trans_eq (by ring)

theorem euler_test (hf : ∀ x, inner ℂ f (j (T x)) = inner ℂ f (j x))
    (x : A) (s : ℝ) (n : ℕ) :
    inner ℂ f (j ((step T s ^ n) x)) = ((1:ℂ)+s)^n * inner ℂ f (j x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,step_apply,map_add,map_smul,inner_add_right,inner_smul_right,
      hf,ih,pow_succ]
    ring

theorem euler_compare (hf : ∀ x, inner ℂ f (j (T x)) = inner ℂ f (j x))
    (x : A) (hs : 0 ≤ s) (n : ℕ) :
    (1+(n:ℝ)*s)*‖inner ℂ f (j x)‖ ≤ ‖f‖*‖j ((step T s ^ n) x)‖ := by
  apply le_trans _ (norm_inner_le_norm (𝕜 := ℂ) _ _)
  rw [euler_test hf,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) n) (norm_nonneg _)

end AnalyticCore
end Kitaev
