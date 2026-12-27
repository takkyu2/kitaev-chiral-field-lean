module

public import Chiral.Ordered

/-!
# A truncation estimate for arbitrarily long time-ordered products
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Pauli Frequency Scale Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {s k r n : ℕ}
variable {X Y V G : Obs L} {a b c t u v ε : ℝ} {W : Cell L → Obs L}

variable {H : ℕ → Cell L → Obs L}

def whole (H : ℕ → Cell L → Obs L) (j : ℕ) := ∑ q, H j q
def part (H : ℕ → Cell L → Obs L) (p : Cell L) (r j : ℕ) :=
  ∑ q ∈ Propagation.cells p r, H j q

theorem whole_skew (hs : ∀ j q, star (H j q) = -H j q) (j : ℕ) :
    star (whole H j) = -whole H j := by simp only [whole,star_sum,hs,Finset.sum_neg_distrib]

theorem part_skew (hs : ∀ j q, star (H j q) = -H j q) (p : Cell L) (r j : ℕ) :
    star (part H p r j) = -part H p r j := by simp only [part,star_sum,hs,Finset.sum_neg_distrib]

theorem pull_step {Z : ℕ → Obs L} (hs : ∀ j, star (Z j) = -Z j) (k : ℕ) (X : Obs L) :
    dress (star (ordered Z (k+1))) X =
      dress (star (ordered Z k)) (flow (Z k) 1 X) := by
  rw [ordered,star_mul,compose,flow_dress (hs k),one_smul]

def runningCost (a b : ℝ) (k : ℕ) := a * Real.exp (rowPrice 5 * b * k)

theorem running_step (a b : ℝ) (k : ℕ) :
    runningCost a b (k+1) = runningCost (a * Real.exp (rowPrice 5*b)) b k := by
  rw [runningCost,runningCost,Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc a]

theorem truncated (hs : ∀ j q, star (H j q) = -H j q)
    (hb : ∀ j q, Envelope q 11 (H j q) b 1) (hx : Watches p 1 0 5 X a) (r k : ℕ) :
    ‖dress (star (ordered (whole H) k)) X - dress (star (ordered (part H p r) k)) X‖ ≤
      k * (outerBill (runningCost a b k) b / ((r:ℝ)+1)) := by
  induction k generalizing X a with
  | zero => simp [ordered]
  | succ j ih =>
    have ha := hx.nn
    have hp := (hb j p).nn
    have hw := rowPrice_nn 5
    have hc : a * Real.exp (rowPrice 5*b) ≤ runningCost a b (j+1) := by
      rw [running_step,runningCost]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
    have hv := split_cost (hb j) (hs j) hx hc (T := Propagation.cells p r) (r := r)
      (fun q hq => (lt_of_not_ge (mt cells_mem.mpr hq)).le)
    have hsmall : Scale.Small 1 (5+6) (whole H j) b :=
      ⟨H j,rfl,fun q => by simpa using hb j q⟩
    have hy := hx.fixed one_pos (whole_skew hs j) hsmall 1
    simp only [Nat.cast_one,one_pow,mul_one,abs_one] at hy
    rw [pull_step (whole_skew hs),pull_step (part_skew hs p r),Nat.cast_succ,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (dress (star (ordered (part H p r) j)) (flow (whole H j) 1 X)) _).trans
    apply add_le_add
    · rw [running_step]
      exact ih hy
    rw [← dress_sub,norm_dress (star_unit (ordered_unit (part_skew hs p r) _))]
    exact hv

theorem cutoff_product (hs : ∀ j q, star (H j q) = -H j q)
    (hb : ∀ j q, Envelope q 11 (H j q) (b*(k:ℝ)⁻¹) 1) (hx : Watches p 1 0 5 X a)
    (hk : 0 < k) (r : ℕ) :
    ‖dress (star (ordered (whole H) k)) X - dress (star (ordered (part H p r) k)) X‖ ≤
      outerBill (a * Real.exp (rowPrice 5*b)) b / ((r:ℝ)+1) := by
  apply (truncated hs hb hx r k).trans_eq
  have hn : (k:ℝ) ≠ 0 := by positivity
  rw [runningCost,mul_assoc (rowPrice 5),mul_assoc b,inv_mul_cancel₀ hn,mul_one]
  unfold outerBill
  field_simp

end SpinLimit
end Kitaev
