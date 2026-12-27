module

public import Chiral.PlanePair

/-!
# Joint contraction limits in the four directions of a star
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

theorem triple {a b c : Axis} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (f : Axis → ℂ) :
    ∑ i, f i = f a + f b + f c := by
  have h := (by decide : ∀ a b c : Axis, a ≠ b → b ≠ c → c ≠ a →
    (Finset.univ : Finset Axis) = {a,b,c}) a b c hab hbc hca
  rw [h,Finset.sum_insert (by simp [hab,Ne.symm hca]),Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton,add_assoc]

theorem dot_row (L : ℕ) [NeZero L] (j : ℕ) {a b c : Axis}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    dot j (armVector (L := L) a) (armVector b) + dot j (armVector (L := L) a) (armVector c) =
      3 * (covered L (j+2):ℂ) - (covered L j:ℂ) := by
  have hh := dot_arms (armVector (L := L) a) j
  rw [triple hab hbc hca,dot_diagonal,dot_symm _ (mirror_arm L a) (mirror_one L),
    dot_one_arm] at hh
  linear_combination hh

theorem dot_other (L : ℕ) [NeZero L] (j : ℕ) {a b : Axis} (hab : a ≠ b) :
    dot j (armVector (L := L) a) (armVector b) =
      (3 * (covered L (j+2):ℂ) - (covered L j:ℂ))/2 := by
  obtain ⟨c,hbc,hca⟩ := (by decide : ∀ a b : Axis, a ≠ b → ∃ c, b ≠ c ∧ c ≠ a) a b hab
  have h₀ := dot_row L j hab hbc hca
  have h₁ := dot_row L j hbc hca hab
  have h₂ := dot_row L j hca hab hbc
  rw [dot_symm j (mirror_arm L b) (mirror_arm L a)] at h₁
  rw [dot_symm j (mirror_arm L c) (mirror_arm L a),
    dot_symm j (mirror_arm L c) (mirror_arm L b)] at h₂
  linear_combination (h₀ + h₁ - h₂)/2

abbrev Index := Option Axis

def label (L : ℕ) [NeZero L] : Index → Weight L
  | none => 1
  | some a => armVector a

theorem dot_label (L : ℕ) [NeZero L] (j : ℕ) (x : Index) :
    dot j (label L x) (label L x) = (covered L j:ℂ) := by
  cases x with
  | none => exact dot_self _ _
  | some a => exact dot_diagonal _ _ _

theorem dot_limit (j : ℕ) (x y : Index) :
    HasLimit (fun p => dot j (label p.side x) (label p.side y)) := by
  cases x with
  | none =>
    cases y with
    | none => simpa only [label,dot_self] using (covered_limit j).cast
    | some b => simpa only [label,dot_one_arm] using (covered_limit (j+1)).cast
  | some a =>
    cases y with
    | none =>
      apply identical (covered_limit (j+1)).cast
      filter_upwards with p
      rw [label,label,dot_symm _ (mirror_arm _ _) (mirror_one _),dot_one_arm]
    | some b =>
      by_cases hh : a = b
      · subst b
        simpa only [dot_label] using (covered_limit j).cast
      apply identical ((((constant (3:ℂ)).mul (covered_limit (j+2)).cast).sub
        (covered_limit j).cast).mul (constant (2:ℂ)⁻¹))
      filter_upwards with p
      rw [label,label,dot_other _ _ hh,div_eq_mul_inv]

end Plane

end Defect
end Kitaev
