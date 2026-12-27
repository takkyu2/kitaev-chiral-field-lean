module

public import Chiral.LegFourier

/-!
# Clifford pairing of opposite wave vectors and control of the null space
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

theorem mode_car (hu : Legs U) (hf : Silent i f) (a : Axis) (b c : Bool) (k l : Cell L) :
    let F := spinMode U f i a
    star (F b k)*F c l + star (F c (-l))*F b (-k) =
      if b = c ∧ k = l then 2 else 0 := by
  dsimp only [spinMode,transform]
  simp only [star_sum,star_smul,coeff_neg,star_star,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have h (p q : Cell L) :
      (coeff a l q*star (coeff a k p)) • (star (localLeg U f i a b p)*localLeg U f i a c q) +
      (star (coeff a k p)*coeff a l q) • (star (localLeg U f i a c q)*localLeg U f i a b p) =
      (star (coeff a k p)*coeff a l q) • (if b = c ∧ p = q then (2:Op d) else 0) := by
    rw [mul_comm (coeff a l q),← smul_add,leg_car hu hf]
  simp only [← Finset.sum_add_distrib,h]
  by_cases hb : b = c
  · subst c
    simp only [true_and,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      ← Finset.sum_smul,coeff_orth]
    split <;> simp
  simp [hb]

theorem mode_norm [Nonempty d] (hu : Legs U) (hf : Silent i f) (a : Axis) (b : Bool)
    (k : Cell L) : ‖spinMode U f i a b k‖ ≤ 2 := by
  let F := spinMode U f i a b
  have h : star (F k)*F k + star (F (-k))*F (-k) = 2 := by
    simpa only [and_self,ite_true] using mode_car hu hf a b b k k
  have hh : star (F k)*F k ≤ (4:ℝ) • (1:Op d) := by
    refine (le_add_of_nonneg_right (star_mul_self_nonneg (F (-k)))).trans ?_
    rw [h,show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul,one_add_one_eq_two]
    exact le_add_of_nonneg_right (by norm_num)
  have he : ‖F k‖^2 ≤ (2:ℝ)^2 := by
    rw [sq,← CStarRing.norm_star_mul_self,CStarAlgebra.norm_le_iff_le_algebraMap _
      (sq_nonneg _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one]
    norm_num
    exact hh
  change ‖F k‖ ≤ 2
  nlinarith only [he]

theorem action_transform_star (hu : Legs U) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (b : Bool) (k : Cell L) (T : Op d) :
    action T (star (spinMode U f i a b (-k))) = action T (spinMode U f i a b k) := by
  simp only [spinMode,transform,star_sum,star_smul,coeff_neg,star_star,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨z,hz⟩ := leg_skew hu f i a b p
  rw [← sub_eq_zero,← smul_sub,← map_sub,← neg_sub,hz,map_neg,map_smul,action_one,
    smul_zero,neg_zero,smul_zero]

theorem amplitude_neg (k : Cell L) : amplitude (-k) = star (amplitude k) := by
  simp [amplitude,root_neg]

theorem mode_star (hu : Legs U) (hf : Silent i f) (a : Axis) (b : Bool)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    star (spinMode U f i a b (-k)) = spinMode U f i a b k := by
  have h := action_transform_star hu f i a (!b) k (free U 0)
  rw [action_star (free_star hu _),mode_action hu hf,mode_action hu hf,Bool.not_not,
    star_smul,star_mul,show star (rate (!b)) = -rate (!b) by
      cases b <;> simp [rate],
    show star (phase (-k) (!b)) = phase k (!b) by cases b <;> simp [phase,amplitude_neg],
    mul_comm (phase k (!b)),neg_mul,neg_smul,neg_neg] at h
  exact smul_right_injective (Op d) (by cases b <;> simp [rate,phase,hk] :
    rate (!b)*phase k (!b) ≠ 0) h

end Bath

end Defect
end Kitaev
