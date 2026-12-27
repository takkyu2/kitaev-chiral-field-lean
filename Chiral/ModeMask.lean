module

public import Chiral.Cover

/-!
# Positive-frequency masks at an arbitrary threshold
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A diagonalization used simultaneously at all scales. -/
structure Chart (A : Op n) where
  U : Op n
  ok : U ∈ unitary (Op n)
  v : n → ℝ
  eq : A = dress U (rd v)

variable {A : Op n} {f q : ℝ → ℝ} {t : ℝ}

def chart (h : star A = A) : Chart A :=
  let ha : A.IsHermitian := h
  ⟨_,ha.eigenvectorUnitary.property,ha.eigenvalues,ha.spectral_theorem⟩

namespace Chart
def eval (c : Chart A) (f : ℝ → ℝ) : Op n := dress c.U (rd (fun i => f (c.v i)))

theorem star_eval (c : Chart A) (f : ℝ → ℝ) : star (c.eval f) = c.eval f :=
  dress_herm _ (rd_herm _)

theorem mul_eval (c : Chart A) (f q : ℝ → ℝ) :
    c.eval f * c.eval q = c.eval (fun x => f x * q x) := by
  rw [eval,eval,← dress_mul c.ok,rd_mul]; rfl

theorem sub_eval (c : Chart A) (f q : ℝ → ℝ) :
    c.eval f - c.eval q = c.eval (fun x => f x - q x) := by
  rw [eval,eval,← dress_sub,← rd_sub]; rfl

theorem scale_eval (c : Chart A) (a : ℝ) (f : ℝ → ℝ) :
    a • c.eval f = c.eval (fun x => a * f x) := by
  rw [eval,← dress_smul,rd_scale]; rfl

theorem eval_mono (c : Chart A) (h : ∀ x, f x ≤ q x) : c.eval f ≤ c.eval q :=
  dress_mono _ (rd_mono fun _i => h _)

theorem eval_const (c : Chart A) (a : ℝ) : c.eval (fun _ => a) = a • (1:Op n) := by
  rw [eval,rd_const,dress_smul,dress_one c.ok]

theorem eval_part (c : Chart A) : energyPart A = c.eval (fun x => |x| + x) := by
  have he : magnitude A = dress c.U (rd fun i => |c.v i|) := by
    conv_lhs => rw [c.eq]
    rw [magnitude,show star (dress c.U (rd c.v)) = dress c.U (rd c.v) from
      dress_herm _ (rd_herm _),← dress_mul c.ok,rd_mul,dress_sqrt c.ok
        (fun i => mul_self_nonneg (c.v i))]
    simp only [← sq,Real.sqrt_sq_eq_abs]
  rw [energyPart,he,eval,rd_add,dress_add]
  exact congrArg (_ + ·) c.eq

end Chart

/-- Rises from zero at t to one at 2t. -/
def mask (t x : ℝ) := if x ≤ 0 then 0 else 1 - Frequency.low (2*t) x

theorem mask_range (t x : ℝ) : 0 ≤ mask t x ∧ mask t x ≤ 1 := by
  unfold mask Frequency.low
  split
  · norm_num
  exact ⟨sub_nonneg.mpr Frequency.peak.le_one,sub_le_self _ Frequency.peak.nonneg⟩

theorem mask_zero (ht : 0 < t) {x : ℝ} (h : x ≤ t) : mask t x = 0 := by
  unfold mask
  split
  · rfl
  next hn =>
    rw [Frequency.low_one (by positivity) (by rw [abs_of_pos (lt_of_not_ge hn)]; linarith),sub_self]

theorem mask_one (ht : 0 < t) {x : ℝ} (h : 2*t ≤ x) : mask t x = 1 := by
  rw [mask,ite_eq_right (by linarith : ¬ x ≤ 0),Frequency.low_zero (by positivity)
    (h.trans (le_abs_self x)),sub_zero]

theorem mask_cost (ht : 0 < t) (x : ℝ) :
    t * (mask t x * mask t x) ≤ |x| + x := by
  by_cases hx : x ≤ t
  · rw [mask_zero ht hx,zero_mul,mul_zero]
    linarith [neg_le_abs x]
  have h := mask_range t x
  have h₁ : mask t x * mask t x ≤ 1 := (mul_le_mul h.2 h.2 h.1 zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_of_le_one_right ht.le h₁).trans (by linarith [abs_nonneg x])

theorem Chart.masked (c : Chart A) (ht : 0 < t) :
    let F := c.eval (mask t)
    F*star F ≤ 1 ∧ t • (F*star F) ≤ energyPart A := by
  dsimp only
  rw [c.star_eval,c.mul_eval,c.scale_eval,c.eval_part]
  refine ⟨(c.eval_mono (q := fun _ => 1) (fun x => ?_)).trans_eq
    ((c.eval_const 1).trans (one_smul ℝ _)), c.eval_mono (mask_cost ht)⟩
  have h := mask_range t x
  exact (mul_le_mul h.2 h.2 h.1 zero_le_one).trans_eq (one_mul 1)

end Shell
end Kitaev
