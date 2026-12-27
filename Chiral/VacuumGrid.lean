module

public import Chiral.OddBoxes

/-!
# Certified integer data for every radial moment through degree 123
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Scan

def compact (t : List Box) := t.all fun b => decide (b.2 ≤ (10:ℤ)^74)

theorem checked : bounds.length = 62 ∧ compact bounds = true := by decide +kernel

theorem locate (t : List Box) (k n : ℕ) (ht : Tracks L k t)
    (hn : n < t.length) : Holds (oddMean L (k+n)) t[n]! := by
  induction t generalizing k n with
  | nil => simp at hn
  | cons a t ih =>
    rw [Tracks] at ht
    cases n with
    | zero => simpa using ht.1
    | succ n =>
      rw [show k+n.succ = k+1+n by omega]
      simpa using ih (k+1) n ht.2 (by simpa using hn)

def unit : ℤ := 10^44
def tab (j : ℕ) : ℤ :=
  if j%2 = 0 then (unit * moment (j/2)) / (9:ℤ)^(j/2)
  else (unit * bounds[j/2]!.1) / base

theorem odd_interval (hL : 10^430 ≤ L) {n : ℕ} (hn : n ≤ 61) :
    |precision * oddMean L n - (bounds[n]!.1:ℝ)| ≤ 10^74 := by
  have hm : n < bounds.length := by rw [checked.1]; omega
  have h := locate bounds 0 n (track_odd hL) hm
  rw [zero_add] at h
  have hc := (List.all_eq_true.mp checked.2) bounds[n] (List.getElem_mem hm)
  have ht : (bounds[n]!.2:ℝ) ≤ 10^74 := by
    rw [getElem!_pos bounds n hm]
    exact_mod_cast of_decide_eq_true hc
  exact le_trans h ht

theorem round_down (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ) / b - ((a/b:ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv a b)
  rw [Int.cast_add,Int.cast_mul] at he
  have hn : 0 ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have hl : ((a%b:ℤ):ℝ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith

theorem table_error (hL : 10^430 ≤ L) {j : ℕ} (hj : j ≤ 123) :
    |(unit:ℝ) * radial L j - (tab j:ℝ)| ≤ 2 := by
  rw [tab]
  split
  next hj' =>
    have hm : j / 2 < L := lt_of_le_of_lt (by omega : j/2 ≤ 61)
      ((by decide +kernel : (61:ℕ) < 10^430).trans_le hL)
    have he : radial L j = (moment (j/2):ℝ) / 9^(j/2) := by
      rw [← radial_even hm, show 2*(j/2) = j by omega]
    rw [he,← mul_div_assoc]
    have hu := round_down (unit * moment (j/2)) (9^(j/2)) (by positivity)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] at hu
    exact hu.trans (by norm_num)
  next hj' =>
    have hv := odd_interval hL (by omega : j/2 ≤ 61)
    rw [oddMean,show 2*(j/2)+1 = j by omega] at hv
    have hp : (0:ℤ) < base := by norm_num [base]
    have hu := round_down (unit * bounds[j/2]!.1) base hp
    rw [Int.cast_mul] at hu
    refine (abs_sub_le _ ((unit:ℝ) * bounds[j/2]!.1 / base) _).trans ?_
    refine (add_le_add ?_ hu).trans (show (1:ℝ)+1 ≤ 2 by norm_num)
    unfold precision base at hv
    norm_num [unit,base] at hv ⊢
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem first (hL : 10^430 ≤ L) :
    |radial L 1 - 52486574585063121916489739435883989674055539/10^44| ≤ 2/10^44 := by
  have he := table_error hL (show 1 ≤ 123 by decide)
  rw [show tab 1 = 52486574585063121916489739435883989674055539 by decide +kernel] at he
  norm_num [unit] at he ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

end Scan

end Defect
end Kitaev
