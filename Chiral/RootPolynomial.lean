module

public import Chiral.Radial

/-!
# Exact Euler defect of the truncated square root
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Polynomial

def W : Polynomial ℝ := C (1/9) * Y
def cutoff : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => cutoff n + C (central (n+1) - central n) * W^(n+1)
def loss (n : ℕ) := C (central n) * W^n

theorem W_eval (x : ℝ) : W.eval x = 1-x/9 := by
  simp [W,Y]
  ring

theorem cutoff_eval (n : ℕ) (x : ℝ) : (cutoff n).eval x = approxHigh n (1-x/9) := by
  induction n with
  | zero => simp [cutoff,approxHigh,approxLow,seriesN,central_zero]
  | succ n ih => rw [cutoff,eval_add,eval_mul,eval_C,eval_pow,W_eval,ih,high_next]

theorem div_scaled (p : Polynomial ℝ) (c x : ℝ) :
    divergence (C c * p) x = c * divergence p x := by
  simp only [divergence,derivative_C_mul,eval_mul,eval_C]
  ring

theorem div_sum (p q : Polynomial ℝ) (x : ℝ) :
    divergence (p+q) x = divergence p x + divergence q x := by
  simp only [divergence,map_add,eval_add]
  ring

theorem div_cutoff (n k : ℕ) (hn : n+k+1 < L) :
    meanCell (fun i : Cell L => divergence (X^k*cutoff n) (bandSq i)) = 0 := by
  induction n with
  | zero => rw [cutoff,mul_one]; exact div_band (by omega)
  | succ n ih =>
    have he : X^k * (C (central (n+1) - central n) * W^(n+1)) =
        C ((central (n+1)-central n)*(1/9)^(n+1)) * (Y^(n+1)*X^k) := by
      rw [W,mul_pow,map_mul,map_pow]; ring
    rw [cutoff,mul_add,he]
    simp_rw [div_sum,div_scaled]
    rw [mean_add,mean_scale,ih (by omega),div_both hn,mul_zero,add_zero]

theorem W_deriv (n : ℕ) :
    derivative (W^(n+1)) = C (-(n+1:ℝ)/9) * W^n := by
  rw [derivative_pow,Nat.add_sub_cancel,W,Y,derivative_C_mul,derivative_sub,
    derivative_C,derivative_X,Nat.cast_succ]
  rw [show -(n+1:ℝ)/9 = -((n+1)*(1/9)) by ring,map_neg,map_mul,map_add,map_one]
  ring

theorem cutoff_ode (n : ℕ) :
    C 2 * X * derivative (cutoff n) = cutoff n - loss n := by
  induction n with
  | zero => simp [cutoff,loss,central_zero]
  | succ n ih =>
    have he : 2*(central (n+1)-central n)*(-(n+1:ℝ)/9) = central n / 9 := by
      linarith only [central_step n]
    have hh := congrArg (C : ℝ →+* Polynomial ℝ) he
    rw [map_mul,map_mul,map_sub,div_eq_mul_one_div (central n),map_mul] at hh
    rw [cutoff,map_add,derivative_C_mul,W_deriv,mul_add,ih,loss,loss,pow_succ,map_sub]
    rw [show W = C (1/9) * (C 9 - X) from rfl]
    have hn : C ((1:ℝ)/9) * C 9 = 1 := by rw [← map_mul]; norm_num
    linear_combination X*(C (1/9)*(C 9-X))^n*hh +
      C (central n)*(C (1/9)*(C 9-X))^n*hn

theorem loss_deriv (n : ℕ) :
    (X - C 9) * derivative (loss n) = C (n:ℝ) * loss n := by
  cases n with
  | zero => simp [loss]
  | succ n =>
    rw [loss,derivative_C_mul,W_deriv,pow_succ,Nat.cast_succ,neg_div,div_eq_mul_one_div
      (n+1:ℝ),map_neg,map_mul,W,Y]
    ring

theorem cutoff_ode₂ (n : ℕ) :
    C 4 * X^2 * (X-C 9) * derivative (derivative (cutoff n)) =
      (X-C 9) * (loss n - cutoff n) - C 2 * X * C (n:ℝ) * loss n := by
  have he := congrArg derivative (cutoff_ode n)
  rw [mul_assoc,derivative_C_mul,derivative_mul,derivative_X,one_mul,map_sub] at he
  have hc : (C (4:ℝ)) = C 2 * C 2 := by rw [← map_mul]; norm_num
  rw [hc]
  have h2 : (C (2:ℝ)) = 2 := by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]
  rw [h2] at he ⊢
  have hv := cutoff_ode n
  rw [h2] at hv
  linear_combination 2*X*(X-C 9)*he - (X-C 9)*hv - 2*X*loss_deriv n

end Defect
end Kitaev
