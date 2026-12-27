module

public import Chiral.Walk

/-!
# Changing from the band moments to the complementary moments by a polynomial identity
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

def divergence (f : Polynomial ℝ) (x : ℝ) : ℝ :=
  (x-3)*f.eval x + (3*x^2-20*x+9)*(derivative f).eval x +
  x*(x-1)*(x-9)*(derivative (derivative f)).eval x

theorem div_next (f : Polynomial ℝ) (x : ℝ) :
    divergence ((C 9-X)*f) x = 9 * divergence f x - divergence (X*f) x := by
  rw [sub_mul]
  simp only [divergence,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C]
  ring

def Y : Polynomial ℝ := C 9 - X

theorem div_pow (n : ℕ) (x : ℝ) : divergence (X^(n+1)) x =
    (n+2:ℝ)^2 * x^(n+2) - (10*(n+1:ℝ)*(n+2)+3)*x^(n+1) +
      9*(n+1:ℝ)^2*x^n := by
  cases n <;>
    simp only [divergence,derivative_X_pow,Nat.add_sub_cancel,derivative_C_mul,
      eval_mul,eval_C,eval_pow,eval_X,Nat.cast_add,Nat.cast_one] <;> ring

theorem div_flip (n : ℕ) (x : ℝ) : divergence (Y^(n+1)) x =
    (17*(n+1:ℝ)*(n+2)+6)*(9-x)^(n+1) -
      (n+2:ℝ)^2*(9-x)^(n+2) - 72*(n+1:ℝ)^2*(9-x)^n := by
  have h (n : ℕ) : derivative (Y^(n+1)) = -(C ((n:ℝ)+1)*Y^n) := by
    rw [derivative_pow,Nat.add_sub_cancel,Y,derivative_sub,derivative_C,derivative_X]
    simp
  cases n with
  | zero => simp [divergence,Y,derivative_sub]; ring
  | succ n =>
    simp only [divergence,h,map_neg,derivative_C_mul,eval_mul,eval_C,eval_pow,eval_neg,
      Nat.cast_succ,show ∀ x : ℝ, Y.eval x = 9-x by simp [Y]]
    ring

theorem div_band {n : ℕ} (hn : n+1 < L) :
    meanCell (fun i : Cell L => divergence (X^n) (bandSq i)) = 0 := by
  cases n with
  | zero =>
    have he (x : ℝ) : divergence (X^0) x = x^1-3 := by simp [divergence]
    simp_rw [he]
    rw [mean_sub,mean_const,moment_eq hn]
    norm_num [show moment 1 = 3 by decide +kernel]
  | succ n =>
    simp_rw [div_pow]
    rw [mean_add,mean_sub,mean_scale,mean_scale,mean_scale,moment_eq (by omega),
      moment_eq (by omega),moment_eq (by omega)]
    exact recurrence n

theorem div_both {n k : ℕ} (hn : n+k+1 < L) :
    meanCell (fun i : Cell L => divergence (Y^n*X^k) (bandSq i)) = 0 := by
  induction n generalizing k with
  | zero => rw [pow_zero,one_mul]; exact div_band (by omega)
  | succ n ih =>
    have he : Y^(n+1)*X^k = (C 9-X)*(Y^n*X^k) := by rw [pow_succ',mul_assoc]; rfl
    have hx : (X:Polynomial ℝ)*(Y^n*X^k) = Y^n*X^(k+1) := by ring
    simp_rw [he,div_next,hx]
    rw [mean_sub,mean_scale,ih (k := k) (by omega),ih (k := k+1) (by omega),mul_zero,sub_zero]

def walks (L : ℕ) [NeZero L] (n : ℕ) :=
  meanCell (fun i : Cell L => (9-bandSq i)^n)

theorem walks_rec {n : ℕ} (hn : n+2 < L) :
    (n+2:ℝ)^2*walks L (n+2) + 72*(n+1:ℝ)^2*walks L n =
      (17*(n+1:ℝ)*(n+2)+6)*walks L (n+1) := by
  have he := div_both (n := n+1) (k := 0) (L := L) (by omega)
  simp_rw [pow_zero,mul_one,div_flip] at he
  rw [mean_sub,mean_sub,mean_scale,mean_scale,mean_scale] at he
  unfold walks
  linarith only [he]

end Defect
end Kitaev
