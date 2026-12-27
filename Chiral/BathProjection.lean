module

public import Chiral.BathBasis

/-!
# Projection in the cyclic subspace with a quantitative error budget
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

abbrev Family := ℕ → (ℝ → ℝ)

def Ortho (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (q : Family) : Prop :=
  ∀ i < n, ∀ j < n, integrate L s (q i) (q j) = if i = j then 1 else 0

def Almost (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (p : Family) : Prop :=
  ∀ i < n, ∀ j < n, |integrate L s (p i) (p j) - (if i = j then 1 else 0)| ≤ ε

def radius (i : ℕ) : ℝ := 4^(i+1) * ε

def close (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (p q : Family) : Prop :=
  ∀ i < n, size L s (q i - p i) ≤ radius i

variable {s : Profile} {n : ℕ} {p q : Family} {x y : ℝ → ℝ}

theorem rad_lo (i : ℕ) : 4*ε ≤ radius i := by
  unfold radius
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ i+1)) (by norm_num [ε])

theorem rad_hi {i : ℕ} (hi : i < 15) : radius i ≤ 2 / 10^11 := by
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show i+1 ≤ 15 by omega)
  exact (mul_le_mul_of_nonneg_right hh (by norm_num [ε] : 0 ≤ ε)).trans (by norm_num [ε])

theorem radius_sum (n : ℕ) :
    2*(∑ i ∈ Finset.range n, (ε + (11/10)*radius i)) + ε ≤ radius n := by
  induction n with
  | zero => norm_num [radius,ε]
  | succ n ih =>
    have hr : radius (n+1) = 4*radius n := by unfold radius; rw [pow_succ (4:ℝ) (n+1)]; ring
    rw [Finset.sum_range_succ,hr]
    linarith [rad_lo n,show 0 ≤ ε by norm_num [ε]]

theorem Ortho.size_eq (hq : Ortho L s n q) {i : ℕ} (hi : i < n) : size L s (q i) = 1 := by
  simp [size,hq i hi i hi]

theorem Almost.size_diff (hp : Almost L s n p) {i : ℕ} (hi : i < n) :
    |size L s (p i) - 1| ≤ ε := by
  have he := hp i hi i hi
  rw [ite_eq_left rfl,← size_sq,show size L s (p i)^2 - 1 =
    (size L s (p i) - 1)*(size L s (p i) + 1) by ring,abs_mul] at he
  exact (le_mul_of_one_le_right (abs_nonneg _)
    ((le_add_of_nonneg_left (size_nn L s (p i))).trans (le_abs_self _))).trans he

def proj (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (x : ℝ → ℝ) (q : Family) :=
  ∑ i ∈ Finset.range n, (integrate L s x (q i)) • q i

theorem prod_sum (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (f : Family) (y : ℝ → ℝ) :
    integrate L s (∑ i ∈ Finset.range n, f i) y =
      ∑ i ∈ Finset.range n, integrate L s (f i) y := by
  induction n with
  | zero => simp [integrate,mean_const]
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,prod_add,ih]

theorem size_sum (L : ℕ) [NeZero L] (s : Profile) (n : ℕ) (f : Family) :
    size L s (∑ i ∈ Finset.range n, f i) ≤ ∑ i ∈ Finset.range n, size L s (f i) := by
  induction n with
  | zero => simp [size_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (size_add L s _ _).trans (add_le_add ih le_rfl)

theorem residual_perp (x : ℝ → ℝ) (hq : Ortho L s n q) {i : ℕ} (hi : i < n) :
    integrate L s (x - proj L s n x q) (q i) = 0 := by
  rw [prod_sub,proj,prod_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [prod_scale,hq i hi i hi,ite_eq_left rfl,mul_one,sub_self]
  intro j hj hji
  rw [prod_scale,hq j (Finset.mem_range.mp hj) i hi,ite_eq_right hji,mul_zero]

end Bath

end Defect
end Kitaev
