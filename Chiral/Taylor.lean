module

public import Chiral.Duhamel

/-!
# Taylor identities with their operator-valued tails
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory
variable {d : Type} [Fintype d] [DecidableEq d] {U A V D : Op d}

theorem kernel_int (n : ℕ) : ∫ t in (0:ℝ)..1, kernel n t = 1/((n+1).factorial:ℝ) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => kernel_deriv n t) ((kernel_cont n).neg.intervalIntegrable 0 1)
  simpa [kernel] using he

theorem tail_le (hu : star U = -U) (X : Op d) (n : ℕ) :
    ‖tail U X n‖ ≤ ‖X‖/((n+1).factorial:ℝ) := by
  have hf : Continuous fun t => kernel n t * ‖X‖ := (kernel_cont n).mul continuous_const
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    (hf.intervalIntegrable (μ := volume) 0 1)).trans_eq
  · rw [intervalIntegral.integral_mul_const,kernel_int]
    ring
  filter_upwards with t ht
  have hh : 0 ≤ kernel n t := div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
  rw [weighted,norm_smul,Real.norm_of_nonneg hh,flow_norm hu]

def b₂ (X U : Op d) := bracket (bracket X U) U
def b₃ (X U : Op d) := bracket (b₂ X U) U
def b₄ (X U : Op d) := bracket (b₃ X U) U

theorem order2 (U X : Op d) :
    flow U 1 X = X + bracket X U + (1/2:ℝ) • b₂ X U + tail U (b₃ X U) 2 := by
  rw [duhamel,tail_step,tail_step _ _ 1]
  norm_num [Nat.factorial,b₂,b₃]
  abel

theorem order3 (U X : Op d) :
    flow U 1 X = X + bracket X U + (1/2:ℝ) • b₂ X U + (1/6:ℝ) • b₃ X U +
      tail U (b₄ X U) 3 := by
  rw [order2,tail_step]
  norm_num [Nat.factorial,b₄]
  abel

def fourth (A V U : Op d) := tail U (b₄ A U) 3 + tail U (b₃ V U) 2

theorem fourth_le (hu : star U = -U) (A V : Op d) :
    ‖fourth A V U‖ ≤ ‖b₄ A U‖/24 + ‖b₃ V U‖/6 := by
  apply (norm_add_le _ _).trans
  apply (add_le_add (tail_le hu _ 3) (tail_le hu _ 2)).trans_eq
  norm_num [Nat.factorial]

theorem expand_exact (he : V + bracket A U = D) :
    flow U 1 (A+V) = A + D + y₂ V D U + y₃ V D U + fourth A V U := by
  rw [flow_add,order3 U A,order2 U V,← he,y₂,y₃,fourth]
  have hs (X Y : Op d) : bracket (X+Y) U = bracket X U + bracket Y U := by
    rw [bracket,bracket,bracket,add_mul,mul_add]; abel
  simp only [b₃,b₂,hs]
  module

end Frequency
end Kitaev
