module

public import Chiral.PlanePowers
public import Chiral.NuclearLeft

/-!
# A small modulation preserves finite nuclear cost
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A B G : Op n}
variable {u v w : n → ℂ} {Q : (n → ℂ) → Prop} {a b c t h r : ℝ}
variable {K J M N : ℕ}

variable {z : n → ℂ} {f : n → ℕ}

def vary (z : n → ℂ) (f : n → ℕ) (B : Op n) := of fun i j => B i j * (1+z i)^(f j)

omit [Fintype n] [DecidableEq n] in
theorem vary_single (hf : ∀ j, f j ≤ N) (z u v : n → ℂ) :
    vary z f (rankTerm u v) - rankTerm u v = ∑ k ∈ powers N,
      rankTerm (fun i => u i * z i^k) (fun j => v j * ((f j).choose k:ℂ)) := by
  ext i j
  rw [Matrix.sub_apply,Matrix.sum_apply,vary,of_apply,extend_power _ (hf j),mul_add,mul_one,
    add_sub_cancel_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rankTerm,of_apply]
  ring

omit [DecidableEq n] in
theorem Nuclear.varying (hB : Nuclear B b) (hf : ∀ j, f j ≤ N) (ht : 0 ≤ t)
    (hz : ∀ i, ‖z i‖ ≤ t) : Nuclear (vary z f B - B) (b*((1+t)^N-1)) := by
  have ht' : 0 ≤ (1+t)^N - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  induction hB with
  | zero =>
    rw [show vary z f 0 = 0 from by ext; simp [vary],sub_zero,zero_mul]
    exact .zero
  | single u v =>
    rw [vary_single hf,← price_powers,Finset.mul_sum]
    apply Nuclear.sum
    intro j _
    apply (Nuclear.single _ _).raise
    have hu : length (fun i => u i * z i^j) ≤ length u*t^j := by
      apply length_mono _ (by positivity)
      intro i
      rw [norm_mul,norm_pow]; gcongr; exact hz i
    have hv : length (fun i => v i * ((f i).choose j:ℂ)) ≤ length v*N.choose j := by
      apply length_mono _ (by positivity)
      intro i
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (choose_le (hf i) j) (norm_nonneg _)
    exact (mul_le_mul hu hv (length_nonneg _) (mul_nonneg (length_nonneg _) (by positivity))).trans_eq
      (by ring)
  | @add A B a b _ _ ha hb =>
    rw [show vary z f (A+B) = vary z f A + vary z f B by ext; simp [vary,add_mul],
      add_sub_add_comm,add_mul]
    exact ha.add hb
  | raise _ he ha => exact ha.raise (mul_le_mul_of_nonneg_right he ht')

omit [DecidableEq n] in
theorem Nuclear.difference (hB : Nuclear B b) (hf : ∀ j, f j ≤ N) (ht : 0 ≤ t)
    (hz : ∀ i, ‖z i‖ ≤ t) (hs : (N:ℝ)*t ≤ 1/2) :
    Nuclear (vary z f B - B) (b*(2*(N*t))) :=
  (hB.varying hf ht hz).raise (mul_le_mul_of_nonneg_left (little_power ht hs) hB.nn)

end Soft
end Kitaev
