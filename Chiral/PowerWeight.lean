module

public import Chiral.Meeting

/-!
# Short time bounds for interactions with all polynomial moments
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

def power (i : Site L) (p : ℕ) (x : Index (Site L)) := ((rad i.1 x.1.1:ℝ)+1)^p

omit [NeZero L] in
theorem power_nn (i : Site L) (p : ℕ) (j : Index (Site L)) : 0 ≤ power i p j := by
  unfold power; positivity

theorem power_ratio (i : Site L) (p r : ℕ) :
    Ratio (power i p) r (2^p * ((r:ℝ)+1)^p) := by
  intro x j hr
  have hh := rad_triangle i.1 j.1.1 x.1.1
  rw [rad_symm j.1.1 x.1.1] at hh
  have ht : (rad i.1 x.1.1:ℝ) ≤ rad i.1 j.1.1 + 2*(r:ℝ) := by
    exact_mod_cast hh.trans (Nat.add_le_add_left hr _)
  unfold power
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

def speedCost (f : ℕ → ℝ) (p : ℕ) := 128*2^p * f (p+4)

theorem Rapid.power_row (h : Rapid A f) (i : Site L) (p : ℕ) :
    RowBound A gen (power i p) (speedCost f p) := by
  obtain ⟨α,T,X,R,w,rfl,hl,hb⟩ := h
  let k (j : α) := cost (R j) (w j) (2^p * ((R j:ℝ)+1)^p)
  have hh : ∑ j ∈ T, k j ≤ speedCost f p := by
    unfold speedCost
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb (p+4)) (by positivity))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by unfold k cost; rw [pow_add]; ring)
  intro V a ha ht x
  exact (row_sum T X k (power_nn i p) (fun j hj => (hl j hj).row
    (power_nn i p) (by positivity) (power_ratio i p _)) V a ha ht x).trans
    (mul_le_mul_of_nonneg_right hh ha)

theorem initial_power (hV : Local i s V) (p : ℕ) (j : Index (Site L)) :
    power i p j * ‖bracket (gen j) V‖ ≤ 2 * ‖V‖ * ((s:ℝ)+1)^p := by
  by_cases hj : j ∈ region i.1 s
  · have hx : power i p j ≤ ((s:ℝ)+1)^p := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (region_mem.mp hj)) _) _
    have hh := bracket_le (gen j) V
    rw [gen_norm,mul_one] at hh
    rw [mul_comm]
    exact mul_le_mul hh hx (power_nn _ _ _) (by positivity)
  rw [bracket,(outside hV j hj).eq,sub_self,norm_zero,mul_zero]
  positivity

theorem Rapid.cone (ha : A.IsHermitian) (h : Rapid A f) (hV : Local i s V)
    {t : ℝ} (ht : |t| ≤ 1) (p : ℕ) (j : Index (Site L)) :
    power i p j * ‖bracket (gen j) (evolve A t V)‖ ≤
      2 * ‖V‖ * ((s:ℝ)+1)^p * exp (speedCost f p) := by
  have hh : 0 ≤ speedCost f p := mul_nonneg (by positivity) (h.nonneg _)
  apply (propagate ha V (power_nn i p) hh (h.power_row i p) (by positivity)
    (initial_power hV p) t j).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_of_le_one_right hh ht)) (by positivity)

end Propagation
end Kitaev
