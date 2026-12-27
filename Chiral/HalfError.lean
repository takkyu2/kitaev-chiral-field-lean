module

public import Chiral.HalfStep

/-!
# A uniform bound at the two Dirac points and away from them
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Real Set

theorem ntail {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (n:ℝ)*(1-y)*y^n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      _ = ((n:ℝ)*(1-y)*y^n)*y + (1-y)*y^(n+1) := by ring
      _ ≤ 1*y + (1-y)*1 := add_le_add
        (mul_le_mul_of_nonneg_right ih hy.1)
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hy.1 hy.2) (sub_nonneg.mpr hy.2))
      _ = _ := by ring

theorem ER_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 9) {k : ℕ} (hk : k ≤ 128) :
    |ER k x| ≤ 50000 := by
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ : (k:ℝ) ≤ 128 := by exact_mod_cast hk
  have h₄ := Nat.cast_nonneg (α := ℝ) k
  rw [show ER k x = (1-4*((k:ℝ)+1))*(x-1)*(x-9) - 2*(3*x^2-20*x+9) by
    unfold ER DR; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul (mul_le_mul
    (show |1-4*((k:ℝ)+1)| ≤ 515 by rw [abs_le]; constructor <;> linarith)
    (show |x-1| ≤ 9 by rw [abs_le]; constructor <;> linarith)
    (abs_nonneg _) (by norm_num))
    (show |x-9| ≤ 9 by rw [abs_le]; constructor <;> linarith)
    (abs_nonneg _) (by norm_num)
  have hh : |3*x^2-20*x+9| ≤ 500 := by
    rw [abs_le]; constructor <;> nlinarith
  linarith only [h,hh]

theorem remaining_bound (n : ℕ) {k : ℕ} (hk : k ≤ 128) (i : Cell L) :
    |remaining n k (bandSq i)| ≤ 6000*central n := by
  let x := bandSq i
  let y := 1-x/9
  have hx : x ∈ Icc (0:ℝ) 9 := band_mem i
  have hy : y ∈ Icc (0:ℝ) 1 := complement_mem i
  have hv : 0 ≤ x/9 := div_nonneg hx.1 (by norm_num)
  have hz : x/9 ≤ 1 := by linarith [hx.2]
  have ht : ((n:ℝ)*x)*y^n ≤ 9 := by
    have he := ntail hy n
    dsimp only [y] at he ⊢
    linarith only [he]
  have ha : |(ER k x - 2*n*x*(x-1))*y^n| ≤ 50162 := by
    rw [sub_mul,show 2*(n:ℝ)*x*(x-1)*y^n = 2*(n*x*y^n)*(x-1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (2*_ : ℝ),abs_of_nonneg (pow_nonneg hy.1 n),
      abs_of_nonneg (show 0 ≤ 2*(n*x*y^n) from by have := hx.1; have := hy.1; positivity)]
    have h₁ := mul_le_of_le_one_right (abs_nonneg (ER k x)) (pow_le_one₀ hy.1 hy.2 (n := n))
    have h₂ := mul_le_mul (show 2*(n*x*y^n) ≤ 18 by linarith only [ht])
      (show |x-1| ≤ 9 by rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
      (abs_nonneg _) (by norm_num)
    linarith only [h₁,h₂,ER_bound hx hk]
  have hw : remaining n k x = (x/9)^k * ((ER k x - 2*n*x*(x-1))*y^n) * central n / 9 := by
    simp only [remaining,loss,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,W_eval,y]
    ring
  rw [show bandSq i = x from rfl,hw,abs_div,abs_mul,abs_mul,abs_of_nonneg (central_nonneg n),
    abs_of_nonneg (pow_nonneg hv k),abs_of_pos (by norm_num : (0:ℝ) < 9)]
  have hj := mul_le_of_le_one_left (abs_nonneg ((ER k x - 2*n*x*(x-1))*y^n))
    (pow_le_one₀ hv hz (n := k))
  linarith only [mul_le_mul_of_nonneg_right (hj.trans ha) (central_nonneg n),central_nonneg n]

end Defect
end Kitaev
