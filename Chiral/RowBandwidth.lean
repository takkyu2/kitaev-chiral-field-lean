module

public import Chiral.RowCost
public import Chiral.ConeDensity

/-!
# Norm of a row after restriction to a frequency band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {A B G E : Op n} {C D : n → Op d} {i : n} {a t u w : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem atD_norm (h : 0 ≤ A) (i : n) : ‖A i i‖ = atD A i := by
  have he := Complex.nonneg_iff.mp (show 0 ≤ A i i from (nonneg_iff_posSemidef.mp h).diag_nonneg)
  rw [atD,Complex.norm_def,Complex.normSq_apply,← he.2,mul_zero,add_zero,← sq,
    Real.sqrt_sq he.1]

theorem outer_le [Nonempty n] (hb : ‖B‖ ≤ w) (A : Op n) :
    A*B*star (A*B) ≤ w^2 • (A*star A) := by
  have hs := (square_bound ((norm_nonneg _).trans hb)).mp
    (show ‖star B‖ ≤ w by rwa [norm_star])
  rw [star_star] at hs
  convert dress_mono A hs using 1
  · simp only [dress,star_mul,mul_assoc]
  rw [dress_smul,dress,mul_one]

set_option maxHeartbeats 600000 in
theorem row_product_norm [Nonempty d] [Nonempty n] (h : Legs C)
    (ha : 0 ≤ a) (hi : 2*atD (A*star A) i ≤ a^2) (hb : ‖B‖ ≤ w) :
    ‖row C (A*B) i‖ ≤ a*w := by
  have hw := (norm_nonneg _).trans hb
  have he := row_norm_sq h (A*B) i
  have he' := he.trans_eq (congrArg ((2:ℝ)*·) (atD_norm (mul_star_self_nonneg (A*B)) i))
  have hu := atD_mono (outer_le hb A) i
  rw [show atD (w^2 • (A*star A)) i = w^2*atD (A*star A) i by
    rw [atD,atD,Matrix.smul_apply,Complex.real_smul,Complex.re_ofReal_mul]] at hu
  apply le_of_sq_le_sq _ (by positivity)
  apply he'.trans
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_left_comm,mul_pow,mul_comm (a^2)]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg w)

def diskOp (c : Chart G) (u : ℝ) := c.eval (fun x => disk u |x|)

theorem Chart.eval_pow (c : Chart G) (m : ℕ) :
    G^m = c.eval (fun x => x^m) := by
  induction m with
  | zero => simp [c.eval_one]
  | succ m ih =>
    rw [pow_succ,ih]
    conv_lhs => rhs; rw [← c.eval_id]
    rw [c.mul_eval]
    simp [pow_succ]

theorem disk_power [Nonempty n] (c : Chart G) (hu : 0 < u) (m : ℕ) :
    ‖diskOp c u * G^m‖ ≤ (8*u)^m := by
  rw [diskOp,c.eval_pow,c.mul_eval]
  apply c.norm_eval (by positivity)
  intro i
  unfold disk
  split
  next he =>
    rw [one_mul,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  rw [zero_mul,abs_zero]; positivity

end Shell
end Kitaev
