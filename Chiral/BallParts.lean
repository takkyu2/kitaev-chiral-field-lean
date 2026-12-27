module

public import Chiral.FilterProfile

/-!
# Dyadic differences with a common endpoint on the torus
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
variable {v g b : ℝ} {F : Frame (Space L)}

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

def part (i : Site L) (A : Obs L) : ℕ → Obs L
  | 0 => cut i 1 A
  | j+1 => cut i (2^(j+1)) A - cut i (2^j) A

theorem widen (h : Local i r A) (hr : r ≤ s) : Local i s A :=
  fun _ hj => h _ (lt_of_le_of_lt hr hj)

theorem all_local (i : Site L) (A : Obs L) (hr : L ≤ r) : Local i r A := by
  intro j hj
  have hh (x y : ZMod L) : ringDist x y ≤ r :=
    (min_le_left _ _).trans ((ZMod.val_lt (x-y)).le.trans hr)
  exact False.elim (Nat.not_le_of_lt hj (max_le (hh _ _) (hh _ _)))

theorem part_sum (i : Site L) (A : Obs L) :
    ∑ n ∈ Finset.range (L+1), part i A n = A := by
  rw [Finset.sum_range_succ']
  simp only [part]
  rw [Finset.sum_range_sub (fun n => cut i (2^n) A),pow_zero,sub_add_cancel]
  exact (cut_spec _ _ _).2.1 (all_local _ _ Nat.lt_two_pow_self.le)

theorem part_local (i : Site L) (A : Obs L) (n : ℕ) : Local i (2^n) (part i A n) := by
  cases n with
  | zero => exact (cut_spec _ _ _).1
  | succ n =>
    exact (cut_spec _ _ _).1.sub (widen (cut_spec _ _ _).1
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))

theorem part_le (i : Site L) (A : Obs L) (n : ℕ) :
    ‖part i A (n+1)‖ ≤ ‖loss i (2^n) A‖ := by
  have hh : Local i (2^(n+1)) (cut i (2^n) A) :=
    widen (cut_spec _ _ _).1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have he := (cut_spec i (2^(n+1)) (A - cut i (2^n) A)).2.2.1
  rw [map_sub,(cut_spec _ _ _).2.1 hh] at he
  exact he

theorem Profile.part_bound (h : Profile i A f) (p n : ℕ) :
    ‖part i A (n+1)‖ * ((2:ℝ)^(n+1)+1)^p ≤ (2^p * f (p+1)) * ((1:ℝ)/2)^n := by
  have hh := (h (p+1)).2 (2^n)
  push_cast at hh
  have hh' : ‖part i A (n+1)‖ * (((2:ℝ)^(n+1)+1)^p * 2^n) ≤
      2^p * (‖loss i (2^n) A‖ * ((2:ℝ)^n+1)^(p+1)) := by
    have hb : (2:ℝ)^(n+1)+1 ≤ 2*(2^n+1) := by rw [pow_succ]; linarith
    apply (mul_le_mul (part_le i A n)
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb p)
        (show (2:ℝ)^n ≤ 2^n+1 by linarith) (by positivity) (by positivity))
      (by positivity) (norm_nonneg _)).trans_eq
    rw [mul_pow,pow_succ (2^n+1)]; ring
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ) < 2^n),mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem half_sum (k : ℕ) : (∑ n ∈ Finset.range k, ((1:ℝ)/2)^n) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num : (1:ℝ)/2-1 < 0)]
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^k by positivity]

end Propagation
end Kitaev
