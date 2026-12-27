module

public import Chiral.BathSize
public import Chiral.VacuumGrid
public import Chiral.CoeffList

/-!
# Certified moments of four cyclic measures, with missing nodes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def sample (s : Profile) (j : ℕ) : ℤ :=
  match s with
  | .signed b => if b then Scan.tab j - Scan.tab (j+1) else Scan.tab j + Scan.tab (j+1)
  | .radial b => if b then 2*(Scan.tab j - Scan.tab (j+2)) else 2*Scan.tab j

def mu (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) :=
  meanCell fun k : Cell L => energyFrac k ^ j * weightAt s k

def uncut (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) :=
  meanCell fun k : Cell L => energyFrac k ^ j * window s (energyFrac k)

theorem uncut_eq (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) :
    uncut L s j = match s with
      | .signed b => if b then (radial L j - radial L (j+1))/2
                      else (radial L j + radial L (j+1))/2
      | .radial b => if b then radial L j - radial L (j+2) else radial L j := by
  cases s with
  | signed b =>
    cases b <;> simp only [uncut,window,density,radial,Bool.false_eq_true,ite_true,ite_false,
        ← Defect.mean_add,← Defect.mean_sub,div_eq_inv_mul,← mean_scale]
    all_goals
      apply congrArg meanCell
      funext k
      rw [pow_succ]
      ring
  | radial b =>
    cases b <;> simp only [uncut,window,radial,Bool.false_eq_true,ite_true,ite_false,
      ← Defect.mean_sub,mul_one]
    apply congrArg meanCell
    funext k
    rw [pow_add]
    ring

theorem removed (L : ℕ) [NeZero L] (s : Profile) (j : ℕ) :
    |uncut L s j - mu L s j| ≤ 2 / (L:ℝ)^2 := by
  let F (k : Cell L) := energyFrac k ^ j * window s (energyFrac k)
  have he : uncut L s j - mu L s j = (∑ k ∈ nodes L, F k) / (L:ℝ)^2 := by
    rw [uncut,mu,← Defect.mean_sub,meanCell,nodes,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : amplitude k = 0 <;> simp [F,weightAt,h]
  rw [he,abs_div,abs_of_nonneg (sq_nonneg (L:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ nodes L, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have h := window_mem s k
      rw [show F k = _ from rfl,abs_of_nonneg (mul_nonneg (pow_nonneg (frac_mem k).1 j) h.1)]
      exact (mul_le_of_le_one_left h.1 (pow_le_one₀ (frac_mem k).1 (frac_mem k).2)).trans h.2
    _ ≤ 2 := by simpa using (show ((nodes L).card:ℝ) ≤ 2 by exact_mod_cast nodes_le L)

omit [NeZero L] in
theorem large (hL : 10^430 ≤ L) : (10:ℝ)^50 ≤ (L:ℝ) := by
  exact_mod_cast (le_trans (by decide +kernel : (10:ℕ)^50 ≤ 10^430) hL)

theorem sample_error (hL : 10^430 ≤ L) (s : Profile) {j : ℕ} (hj : j ≤ 121) :
    |2 * (Scan.unit:ℝ) * mu L s j - (sample s j:ℝ)| ≤ 9 := by
  have hl := Lpos L
  have hp : 0 < (Scan.unit:ℝ) := by norm_num [Scan.unit]
  have hr : 2 * (Scan.unit:ℝ) * |uncut L s j - mu L s j| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (removed L s j) (by positivity : 0 ≤ 2 * (Scan.unit:ℝ))).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by norm_num [Scan.unit] : 2 * (Scan.unit:ℝ) * 2 ≤ (10^50:ℝ)^2)
      (pow_le_pow_left₀ (by positivity) (large hL) _)
  rw [← abs_of_pos (show 0 < 2 * (Scan.unit:ℝ) by positivity),← abs_mul,abs_le] at hr
  have h₀ := abs_le.mp (Scan.table_error hL (j := j) (by omega))
  have h₁ := abs_le.mp (Scan.table_error hL (j := j+1) (by omega))
  have h₂ := abs_le.mp (Scan.table_error hL (j := j+2) (by omega))
  rw [uncut_eq] at hr
  cases s <;> rename_i b <;> cases b <;> simp only [sample,Bool.false_eq_true,ite_true,ite_false,
    Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at hr ⊢ <;> rw [abs_le] <;> constructor <;> linarith

end Bath

end Defect
end Kitaev
