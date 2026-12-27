module

public import Chiral.BathChain

/-!
# The verified three-term approximations and near-orthogonality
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

open Coeff
variable {c : Chain} {s : Profile} {i j : ℕ}

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

theorem scalar_abs {v a : ℤ} (h : |v| ≤ a * base) : |scalar v| ≤ (a:ℝ) := by
  rw [scalar,abs_div,abs_of_pos base_pos,div_le_iff₀ base_pos]
  exact_mod_cast h

theorem tiny {p : Vector} {f : ℝ → ℝ} (L : ℕ) [NeZero L] (s : Profile)
    (hw : weight₁ p ≤ 10^45) (he : ∀ x, ev x p = (base:ℝ)^2 * f x) :
    size L s f ≤ 1 / 10^19 := by
  apply size_sup _ _ (by norm_num)
  intro x hx
  have hh := (ev_bound hx p).trans (show (weight₁ p:ℝ) ≤ 10^45 by exact_mod_cast hw)
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg (base:ℝ))] at hh
  norm_num [base] at hh
  linarith

namespace Chain

theorem first_bound (h : c.checkChain = true) : |scalar c.first| ≤ 1 := by
  simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha := h.1.1
  simpa using scalar_abs (a := 1) (v := c.first) (by simpa using ha)

theorem tip_bound (L : ℕ) [NeZero L] (s : Profile) (h : c.checkChain = true) :
    size L s (1 - scalar c.first • c.basis 0) ≤ 1 / 10^19 := by
  simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq] at h
  apply tiny L s h.1.2
  intro x
  simp only [tip,ev_plus,ev_scale,ev,Int.cast_neg,Int.cast_pow,Pi.sub_apply,
    Pi.one_apply,Pi.smul_apply,smul_eq_mul,scalar,basis,row]
  have hb := base_pos.ne'
  field_simp
  ring

theorem read_line (h : c.checkChain = true) (hi : i < 14) :
    |scalar (c.α i)| ≤ 6 ∧ |scalar (c.β i)| ≤ 6 ∧ |scalar (c.γ i)| ≤ 6 ∧
    weight₁ (c.remainder i) ≤ 10^45 := by
  simp only [checkChain,Bool.and_eq_true] at h
  have hq := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [checkLine,decide_eq_true_eq] at hq
  exact ⟨by simpa using scalar_abs hq.1, by simpa using scalar_abs hq.2.1,
    by simpa using scalar_abs hq.2.2.1,hq.2.2.2⟩

theorem line_bound (L : ℕ) [NeZero L] (s : Profile) (h : c.checkChain = true) (hi : i < 14) :
    size L s (raise (c.basis i) - c.applyRow c.basis i) ≤ 1 / 10^19 := by
  apply tiny L s (read_line h hi).2.2.2
  intro x
  simp only [remainder,ev_plus,ev_scale,ev,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,
    Int.cast_zero,applyRow,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,scalar,basis,row,raise]
  have hb := base_pos.ne'
  field_simp
  ring

theorem triangle (hL : 10^430 ≤ L) (h : c.checkGram s = true) (hi : i < 15) (hj : j ≤ i) :
    |integrate L s (c.basis i) (c.basis j) - (if i = j then 1 else 0)| ≤ ε := by
  have hg := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr (by omega))
  simpa [basis,apply_ite Int.cast] using pair_bound hL hg

theorem gram_bound (hL : 10^430 ≤ L) (h : c.checkGram s = true) (hi : i < 15) (hj : j < 15) :
    |integrate L s (c.basis i) (c.basis j) - (if i = j then 1 else 0)| ≤ ε := by
  rcases le_total j i with hji|hij
  · exact triangle hL h hi hji
  rw [prod_symm]
  simpa only [eq_comm (a := j) (b := i)] using triangle hL h hj hij

end Chain

end Bath

end Defect
end Kitaev
