module

public import Chiral.RowControl

/-!
# Lieb–Robinson bounds on periodic tori at arbitrary scale
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {μ v b : ℝ}

def weight (i : Site L) (μ : ℝ) (j : Index (Site L)) := exp (μ * rad i.1 j.1.1)

omit [NeZero L] in
theorem weight_nonneg (i : Site L) (μ : ℝ) (j : Index (Site L)) : 0 ≤ weight i μ j :=
  (exp_pos _).le

theorem weight_ratio (i : Site L) (hμ : 0 ≤ μ) (r : ℕ) :
    Ratio (weight i μ) r (exp (μ*(2*r))) := by
  intro x j hr
  unfold weight
  rw [← exp_add,← mul_add,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hμ
  have hh := rad_triangle i.1 j.1.1 x.1.1
  rw [rad_symm j.1.1 x.1.1] at hh
  exact_mod_cast hh.trans ((Nat.add_le_add_left hr _).trans_eq (add_comm _ _))

structure Speed (A : Obs L) (μ v : ℝ) : Prop where
  nonneg : 0 ≤ v
  row (i : Site L) : RowBound A gen (weight i μ) v

theorem Layer.speed (h : Layer A r b) (hμ : 0 ≤ μ) :
    Speed A μ (cost r b (exp (μ*(2*r)))) :=
  ⟨cost_nonneg r h.nonneg (exp_pos _).le,
    fun i => h.row (weight_nonneg _ _) (exp_pos _).le (weight_ratio i hμ _)⟩

theorem Speed.sum {α : Type} (T : Finset α) (F : α → Obs L) (k : α → ℝ)
    (h : ∀ j ∈ T, Speed (F j) μ (k j)) :
    Speed (∑ j ∈ T, F j) μ (∑ j ∈ T, k j) :=
  ⟨Finset.sum_nonneg (fun j hj => (h j hj).nonneg),
    fun i => row_sum _ _ _ (weight_nonneg i _) (fun j hj => (h j hj).row i)⟩

theorem initial (hV : Local i s V) (hμ : 0 ≤ μ) (j : Index (Site L)) :
    weight i μ j * ‖bracket (gen j) V‖ ≤ 2 * ‖V‖ * exp (μ*s) := by
  by_cases hj : j ∈ region i.1 s
  · have hx : weight i μ j ≤ exp (μ*s) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (region_mem.mp hj)) hμ)
    have hh := bracket_le (gen j) V
    rw [gen_norm,mul_one] at hh
    rw [mul_comm]
    exact mul_le_mul hh hx (weight_nonneg _ _ _) (by positivity)
  rw [bracket,(outside hV j hj).eq,sub_self,norm_zero,mul_zero]
  positivity

theorem cone (ha : A.IsHermitian) (hs : Speed A μ v) (hμ : 0 ≤ μ)
    (hV : Local i s V) (t : ℝ) (j : Index (Site L)) :
    ‖bracket (gen j) (evolve A t V)‖ ≤
      2 * ‖V‖ * exp (μ*s + v*|t| - μ*rad i.1 j.1.1) := by
  have hh := propagate ha V (weight_nonneg i μ) hs.nonneg (hs.row i) (by positivity)
    (initial hV hμ) t j
  rw [weight,mul_comm _ ‖_‖,← le_div_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add,
    mul_div_assoc,← Real.exp_sub] at hh
  exact hh

theorem short_cone (ha : A.IsHermitian) (hs : Speed A 1 v)
    (hV : Local i s V) {t : ℝ} (j : Index (Site L))
    (ht : v * |t| ≤ (rad i.1 j.1.1:ℝ) / 2) :
    ‖bracket (gen j) (evolve A t V)‖ ≤
      2 * ‖V‖ * exp s * exp (- (1/2:ℝ) * rad i.1 j.1.1) := by
  apply (cone ha hs zero_le_one hV t j).trans
  rw [mul_assoc (2 * ‖V‖),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith

end Propagation
end Kitaev
