module

public import Chiral.MomentProduct

/-!
# Repeated commutators of finite sums, scalar multiples and products with constants of motion
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

theorem jet_add (H X Y : Op d) (m : ℕ) :
    jet H (X+Y) m = jet H X m + jet H Y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [jet,ih,deltaOp]
    noncomm_ring

omit [DecidableEq d] in
theorem jet_smul (H X : Op d) (s : ℝ) (m : ℕ) :
    jet H (s • X) m = s • jet H X m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [jet,ih,jet,deltaOp,deltaOp,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

omit [DecidableEq d] in
theorem jet_sum {ι : Type} (I : Finset ι) (Z : ι → Op d) (H : Op d) (m : ℕ) :
    jet H (∑ i ∈ I, Z i) m = ∑ i ∈ I, jet H (Z i) m := by
  induction m with
  | zero => simp [jet]
  | succ m ih =>
    rw [jet,ih,deltaOp,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    rfl

omit [DecidableEq d] in
theorem jet_commute (hh : Commute H X) (Y : Op d) (m : ℕ) :
    jet H (X*Y) m = X*jet H Y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [jet,ih,jet,deltaOp,deltaOp,← mul_assoc H X,hh.eq,mul_sub,mul_assoc,mul_assoc]

omit [DecidableEq d] in
theorem jet_step (H X : Op d) (i : ℕ) :
    jet H (deltaOp H X) i = jet H X (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [jet,ih]; rfl

theorem Jets.price (h : Jets H K a w) (_ha : 0 ≤ a) (hw : 0 ≤ w)
    {u : ℝ} (hs : a*w ≤ u) (ht : w ≤ u) : Jets H (deltaOp H K) u u := by
  intro i
  rw [jet_step]
  apply (h (i+1)).trans
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul hs (pow_le_pow_left₀ hw ht _) (by positivity) (hw.trans ht)

theorem Jets.mono (h : Jets H K a w) (ha : 0 ≤ a) (hw : 0 ≤ w) {u v : ℝ}
    (hs : a ≤ u) (ht : w ≤ v) : Jets H K u v := by
  intro i
  apply (h i).trans
  exact mul_le_mul hs (pow_le_pow_left₀ hw ht _) (by positivity) (ha.trans hs)

end Shell
end Kitaev
