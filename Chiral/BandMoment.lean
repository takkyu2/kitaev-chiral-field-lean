module

public import Chiral.Grid

/-!
# Exact short moments of the squared isotropic torus symbol
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

def bandSq (i : Cell L) : ℝ := ‖1 + root i.1 + root i.2‖ ^ 2
def meanCell (v : Cell L → ℝ) : ℝ := (∑ i, v i) / (L:ℝ)^2

theorem Lpos (L : ℕ) [NeZero L] : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L

theorem mean_const (x : ℝ) : meanCell (fun _ : Cell L => x) = x := by
  have h := (Lpos L).ne'
  simp [meanCell,Cell,Fintype.card_prod,ZMod.card,sq]
  field_simp

theorem mean_add (v w : Cell L → ℝ) :
    meanCell (fun i => v i + w i) = meanCell v + meanCell w := by
  rw [meanCell,Finset.sum_add_distrib,add_div]; rfl

theorem mean_sub (v w : Cell L → ℝ) :
    meanCell (fun i => v i - w i) = meanCell v - meanCell w := by
  rw [meanCell,Finset.sum_sub_distrib,sub_div]; rfl

theorem mean_scale (v : Cell L → ℝ) (x : ℝ) :
    meanCell (fun i => x * v i) = x * meanCell v := by
  rw [meanCell,← Finset.mul_sum,mul_div_assoc]; rfl

theorem mean_mono {v w : Cell L → ℝ} (h : ∀ i, v i ≤ w i) : meanCell v ≤ meanCell w :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (sq_nonneg _)

theorem mean_nn {v : Cell L → ℝ} (h : ∀ i, 0 ≤ v i) : 0 ≤ meanCell v :=
  (mean_const (L := L) 0).symm.trans_le (mean_mono h)

theorem shifted_power {n : ℕ} (hn : n < L) (z : ℂ) :
    ∑ i : ZMod L, (‖z + root i‖ ^ 2)^n =
      (L:ℝ) * ∑ j ∈ Finset.range (n+1), ((n.choose j : ℝ)^2 * (‖z‖^2)^j) := by
  let a (j : ℕ) := (n.choose (n-j) : ℂ) * z ^ (n-j)
  have he (i : ZMod L) : polySum (n+1) a (root i) = (z + root i)^n := by
    rw [add_comm z,add_pow,polySum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [a]
    rw [Nat.choose_symm (show j ≤ n by simpa using hj)]
    ring
  have ht := parseval (Nat.succ_le_of_lt hn) a
  simp_rw [he,norm_pow,← pow_mul, Nat.mul_comm n 2,pow_mul] at ht
  rw [ht]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => (n.choose j : ℝ)^2 * (‖z‖^2)^j)]
  simp only [a,norm_mul,Complex.norm_natCast,mul_pow,Nat.add_sub_cancel,← pow_mul]
  simp [Nat.mul_comm,pow_mul]

theorem single_power {n : ℕ} (hn : n < L) :
    ∑ i : ZMod L, (‖1 + root i‖ ^ 2)^n = (L:ℝ) * (Nat.choose (2*n) n : ℝ) := by
  rw [shifted_power hn,← Nat.sum_range_choose_sq,Nat.cast_sum]
  simp

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

def moment (n : ℕ) := tally (fun j => (Nat.fast_choose n j)^2 * (2*j).fast_choose j) (n+1)

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Finset.sum_range_succ]

theorem moment_eq {n : ℕ} (hn : n < L) :
    meanCell (fun i : Cell L => (bandSq i)^n) = moment n := by
  have hh := (Lpos L).ne'
  rw [meanCell,Fintype.sum_prod_type]
  simp only [bandSq,shifted_power hn,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (j) (hj : j ∈ Finset.range (n+1)) :
      ∑ i : ZMod L, (n.choose j : ℝ)^2 * (‖1 + root i‖^2)^j =
      L * ((n.choose j : ℝ)^2 * ((2*j).choose j : ℝ)) := by
    rw [← Finset.mul_sum,single_power (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hn)]
    ring
  rw [Finset.sum_congr rfl ht,← Finset.mul_sum,moment,tally_eq,← Nat.choose_eq_fast_choose]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  field_simp

end Defect
end Kitaev
