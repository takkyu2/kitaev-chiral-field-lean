module

public import Chiral.MaskTail

/-!
# A smooth partition into the two hard signs and a narrow central band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {B D U V G : Op n} {t : ℝ}

def hard (B D : Op n) := B*D*B + Bᵀ*D*Bᵀ
def soft (B : Op n) := 1 - hard B 1

def central (t x : ℝ) := 1 - (mask t x * mask t x + mask t (-x) * mask t (-x))

theorem central_range (ht : 0 < t) (x : ℝ) : 0 ≤ central t x ∧ central t x ≤ 1 := by
  have he (x : ℝ) : mask t x * mask t x ≤ 1 :=
    (mul_le_of_le_one_right (mask_range t x).1 (mask_range t x).2).trans (mask_range t x).2
  unfold central
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))⟩
  rcases le_total x 0 with h|h
  · rw [mask_zero ht (by linarith : x ≤ t),mul_zero,zero_add]
    exact he _
  rw [mask_zero ht (by linarith : -x ≤ t),mul_zero,add_zero]
  exact he _

theorem central_off (ht : 0 < t) {x : ℝ} (hx : 2*t ≤ |x|) : central t x = 0 := by
  unfold central
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h] at hx
    rw [mask_zero ht (by linarith : x ≤ t),mask_one ht hx]; norm_num
  rw [abs_of_nonneg h] at hx
  rw [mask_zero ht (by linarith : -x ≤ t),mask_one ht hx]; norm_num

theorem central_on (ht : 0 < t) {x : ℝ} (hx : |x| ≤ t) : central t x = 1 := by
  rw [central,mask_zero ht ((le_abs_self x).trans hx),mask_zero ht ((neg_le_abs x).trans hx)]
  norm_num

theorem soft_eval (c : Chart G) (hg : Gᵀ = -G) (t : ℝ) :
    soft (c.eval (mask t)) = c.eval (central t) := by
  rw [soft,hard,mul_one,mul_one,c.eval_transpose hg,c.mul_eval,c.mul_eval,c.plus_eval,
    ← c.eval_one,c.sub_eval]
  rfl

theorem soft_limits (c : Chart G) (hg : Gᵀ = -G) (ht : 0 < t) :
    0 ≤ soft (c.eval (mask t)) ∧ soft (c.eval (mask t)) ≤ 1 := by
  rw [soft_eval c hg]
  exact ⟨c.eval_zero ▸ c.eval_mono (f := fun _ => 0) (q := central t)
    (fun x => (central_range ht x).1), (c.eval_mono (f := central t) (q := fun _ => 1)
    (fun x => (central_range ht x).2)).trans_eq c.eval_one⟩

theorem soft_fix (c : Chart G) (hg : Gᵀ = -G) (ht : 0 < t) :
    soft (c.eval (mask (2*t))) * soft (c.eval (mask t)) = soft (c.eval (mask t)) := by
  rw [soft_eval c hg,soft_eval c hg,c.mul_eval]
  congr 1
  funext x
  rcases le_total (2*t) |x| with hx|hx
  · rw [central_off ht hx,mul_zero]
  rw [central_on (by positivity) hx,one_mul]

omit [DecidableEq n] in
theorem hard_symm (B : Op n) (hd : Dᵀ = D) : (hard B D)ᵀ = hard B D := by
  simp only [hard,transpose_add,transpose_mul,transpose_transpose,hd,mul_assoc]
  rw [add_comm]

omit [DecidableEq n] in
theorem hard_star (hb : star B = B) (hd : star D = D) : star (hard B D) = hard B D := by
  simp only [hard,star_add,star_mul,Chart.transpose_star,hb,hd,mul_assoc]

theorem soft_symm (B : Op n) : (soft B)ᵀ = soft B := by
  rw [soft,transpose_sub,transpose_one,hard_symm _ transpose_one]

theorem soft_star (hb : star B = B) : star (soft B) = soft B := by
  rw [soft,star_sub,star_one,hard_star hb (star_one _)]

end Shell
end Kitaev
