module

public import Chiral.ChartLaws

/-!
# Particle-hole symmetry for the cutoff and exact spectral identities
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B D V : Op n}
variable {f g : ℝ → ℝ} {a t : ℝ}

namespace Chart

omit [Fintype n] [DecidableEq n] in
theorem transpose_star (V : Op n) : star Vᵀ = (star V)ᵀ := by ext; rfl

theorem transpose_unit (h : V ∈ unitary (Op n)) : Vᵀ ∈ unitary (Op n) := by
  constructor
  · rw [transpose_star,← transpose_mul,h.2,transpose_one]
  rw [transpose_star,← transpose_mul,h.1,transpose_one]

def reflected (c : Chart A) (h : Aᵀ = -A) : Chart A where
  U := (star c.U)ᵀ
  ok := transpose_unit (star_unit c.ok)
  v i := -c.v i
  eq := by
    have ht := congrArg Matrix.transpose c.eq
    rw [h,dress,transpose_mul,transpose_mul] at ht
    have hv : (rd c.v)ᵀ = rd c.v := diagonal_transpose _
    rw [hv] at ht
    rw [dress,transpose_star,star_star,
      show rd (fun i => -c.v i) = -rd c.v by
        ext i j; by_cases hi : i=j <;> simp [rd,hi],
      mul_neg,neg_mul,mul_assoc,← ht,neg_neg]

theorem eval_transpose (c : Chart A) (h : Aᵀ = -A) (f : ℝ → ℝ) :
    (c.eval f)ᵀ = c.eval (fun x => f (-x)) := by
  rw [c.invariant (c.reflected h) (fun x => f (-x))]
  simp only [eval,reflected,dress,transpose_mul,transpose_star,star_star,
    neg_neg,rd,diagonal_transpose,mul_assoc]

theorem right_eval (c : Chart A) (f : ℝ → ℝ) :
    c.eval f * A = c.eval (fun x => f x * x) := by
  have he := c.mul_eval f (fun x => x)
  rwa [eval_id] at he

theorem left_eval (c : Chart A) (f : ℝ → ℝ) :
    A * c.eval f = c.eval (fun x => x * f x) := by
  have he := c.mul_eval (fun x => x) f
  rwa [eval_id] at he

theorem pow_eval (c : Chart A) (f : ℝ → ℝ) (m : ℕ) :
    (c.eval f)^m = c.eval (fun x => f x ^ m) := by
  induction m with
  | zero => simp [c.eval_one]
  | succ m ih => simp only [pow_succ,ih,c.mul_eval]

theorem eval_pow (c : Chart A) (m : ℕ) : A^m = c.eval (fun x => x^m) := by
  have he := c.pow_eval (fun x => x) m
  rwa [eval_id] at he

theorem norm_mask [Nonempty n] (c : Chart A) (t : ℝ) : ‖c.eval (mask t)‖ ≤ 1 :=
  c.eval_le_one fun x => by rw [abs_of_nonneg (mask_range t x).1]; exact (mask_range _ _).2

end Chart

end Shell
end Kitaev
