module

public import Chiral.RootPolynomial

/-!
# A finite-grid recurrence with an explicit algebraic remainder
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

def alpha (k : ℕ) : ℝ := (2*k+3:ℝ)^2
def beta (k : ℕ) : ℝ := 10*(2*k+3:ℝ)*(2*k+5)+12
def gamma (k : ℕ) : ℝ := 9*(2*k+5:ℝ)^2
def rule (k : ℕ) (a b c : ℝ) := alpha k*a - beta k*b + gamma k*c
def DR (k : ℕ) (x : ℝ) := (3*x^2-20*x+9) + 2*(k+1:ℝ)*(x-1)*(x-9)
def ER (k : ℕ) (x : ℝ) := (x-1)*(x-9) - 2*DR k x
def balance (k : ℕ) (x : ℝ) :=
  alpha k - beta k * (x/9) + gamma k * (x/9)^2

set_option maxHeartbeats 900000 in
theorem div_product (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    divergence (X^(k+1)*p) x = x^k *
    ((((k+2:ℝ)^2 * x^2 - (10*(k+1:ℝ)*(k+2)+3)*x + 9*(k+1:ℝ)^2) * p.eval x) +
      DR k x * x * (derivative p).eval x +
      (x-1)*(x-9)*x^2 * (derivative (derivative p)).eval x) := by
  cases k <;>
    simp only [divergence,DR,derivative_mul,derivative_X_pow,Nat.add_sub_cancel,
      derivative_C,add_zero,zero_mul,zero_add,map_add,eval_add,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_succ,
      Nat.cast_zero] <;> ring

set_option maxHeartbeats 900000 in
theorem div_half (n k : ℕ) (x : ℝ) :
    4 * divergence (X^(k+1)*cutoff n) x =
      x^k * (9 * balance k x * (cutoff n).eval x +
        (ER k x - 2*n*x*(x-1)) * (loss n).eval x) := by
  have he := congrArg (eval x) (cutoff_ode n)
  have hh := congrArg (eval x) (cutoff_ode₂ n)
  simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X] at he hh
  rw [div_product]
  unfold balance alpha beta gamma ER
  linear_combination (norm := (simp only [DR]; ring)) x^k*(2*DR k x)*he + x^k*(x-1)*hh

def smear (L : ℕ) [NeZero L] (n k : ℕ) :=
  meanCell (fun i : Cell L => (bandSq i / 9)^k * (cutoff n).eval (bandSq i))

def remaining (n k : ℕ) (x : ℝ) :=
  (x/9)^k * ((ER k x - 2*n*x*(x-1)) * (loss n).eval x) / 9

theorem smear_rule (n k : ℕ) (hn : n+k+2 < L) :
    rule k (smear L n k) (smear L n (k+1)) (smear L n (k+2)) +
      meanCell (fun i : Cell L => remaining n k (bandSq i)) = 0 := by
  have h (x : ℝ) :
      rule k ((x/9)^k*(cutoff n).eval x) ((x/9)^(k+1)*(cutoff n).eval x)
        ((x/9)^(k+2)*(cutoff n).eval x) + remaining n k x =
        (4 / (9^(k+1):ℝ)) * divergence (X^(k+1)*cutoff n) x := by
    rw [div_mul_eq_mul_div,div_half,rule,balance,remaining]
    simp only [_root_.div_pow,pow_succ]
    field_simp
  have ht := congrArg (meanCell (L := L)) (funext fun i => h (bandSq i))
  simp only [rule,mean_add,mean_sub,mean_scale,div_cutoff n (k+1) (by omega : n+(k+1)+1 < L),
    mul_zero] at ht
  exact ht

end Defect
end Kitaev
