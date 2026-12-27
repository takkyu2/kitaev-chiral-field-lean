module

public import Chiral.HalfBound

/-!
# Endpoint error of a fractional binomial sum from its differential equation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Real Set

def target (k : ℕ) (x : ℝ) := (1-x)^k * √(1-x)
def mulHalf (k n : ℕ) := 2*(k:ℝ)+1-2*n

theorem target_deriv (k : ℕ) {x : ℝ} (hx : x < 1) :
    ∃ d, HasDerivAt (target k) d x ∧ 2*(1-x)*d + (2*k+1:ℝ)*target k x = 0 := by
  have hp := sub_pos.mpr hx
  have hs := (hasDerivAt_id' x).const_sub (1:ℝ)
  have he := (hs.pow k).mul (hs.sqrt hp.ne')
  refine ⟨_,he,?_⟩
  unfold target
  dsimp
  cases k with
  | zero => norm_num; field_simp; nlinarith [sq_sqrt hp.le]
  | succ k =>
    rw [Nat.cast_succ,Nat.add_sub_cancel]
    field_simp
    rw [sq_sqrt hp.le]
    ring

theorem half_barrier (k : ℕ) {f : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt f d t ∧
      0 ≤ 2*(1-t)*d + (2*k+1:ℝ)*f t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : f 0 * target k x ≤ f x := by
  rcases hx.2.eq_or_lt with he|he
  · subst x
    obtain ⟨d,_,ha⟩ := hd 1 hx
    simpa [target] using nonneg_of_mul_nonneg_right
      (show (0:ℝ) ≤ (2*k+1:ℝ)*f 1 by simpa using ha) (by positivity : (0:ℝ) < 2*k+1)
  let g (t : ℝ) := f t / target k t
  have hp (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < target k t := by
    have hh := sub_pos.mpr ht.2
    unfold target; positivity
  have hg (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
    obtain ⟨a,ha,hu⟩ := hd t (Ico_subset_Icc_self ht)
    obtain ⟨b,hb,hv⟩ := target_deriv k ht.2
    refine ⟨_,ha.div hb (hp t ht).ne',div_nonneg ?_ (sq_nonneg _)⟩
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2*(1-t) by linarith [ht.2])
    linarith only [mul_nonneg (hp t ht).le hu,congrArg (f t * ·) hv]
  choose d hd' hn using hg
  have hm : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => if ht : t ∈ Ico (0:ℝ) 1
        then d t ht else 0) (convex_Ico _ _)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [dite_eq_left (interior_subset ht)]
      exact (hd' t _).hasDerivWithinAt
    intro t ht
    rw [dite_eq_left (interior_subset ht)]
    apply hn
  have hs : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,he⟩
  have ha := hm (by simp : (0:ℝ) ∈ Ico 0 1) hs hx.1
  simpa [g,target] using (le_div_iff₀ (hp x hs)).mp ha

def coeffHalf (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -mulHalf k n * coeffHalf k n / (2*(n+1:ℝ))

def approxHalf (k n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (n+1), coeffHalf k j * x^j

theorem half_at_zero (k n : ℕ) : approxHalf k n 0 = 1 := by
  simp [approxHalf,Finset.sum_range_succ',coeffHalf]

theorem half_ode (k n : ℕ) (x : ℝ) :
    ∃ d, HasDerivAt (approxHalf k n) d x ∧
      2*(1-x)*d + (2*k+1:ℝ)*approxHalf k n x = mulHalf k n * coeffHalf k n * x^n := by
  induction n with
  | zero =>
    refine ⟨0,?_,?_⟩
    · simpa [show approxHalf k 0 = fun _ => 1 by ext; simp [approxHalf,coeffHalf]] using
        hasDerivAt_const x (1:ℝ)
    simp [approxHalf,mulHalf,coeffHalf]
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    have hn : approxHalf k (n+1) = approxHalf k n +
        (fun y => coeffHalf k (n+1) * y^(n+1)) := by
      ext; exact Finset.sum_range_succ _ _
    rw [hn]
    refine ⟨_,hd.add (((hasDerivAt_id' x).pow (n+1)).const_mul _),?_⟩
    simp only [Pi.add_apply,Nat.cast_succ,Nat.add_sub_cancel,mul_one,coeffHalf,mulHalf]
    unfold mulHalf at he
    field_simp
    linear_combination (2*(n+1:ℝ))*he

end Defect
end Kitaev
