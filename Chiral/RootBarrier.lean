module

public import Chiral.TaylorRoot

/-!
# A two-sided uniform Taylor estimate, including the spectral endpoint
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
variable {x : ℝ} {n : ℕ}

theorem root_barrier {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 2*(1-t)*f' t + f t)
    (hx : x ∈ Ico (0:ℝ) 1) : f 0 * √(1-x) ≤ f x := by
  let g (t : ℝ) := f t / √(1-t)
  have hp (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < 1-t := sub_pos.mpr ht.2
  have hg (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivAt g ((2*(1-t)*f' t + f t) / (2*√(1-t)^3)) t := by
    have ha := hp t ht
    have hs := ((hasDerivAt_id' t).const_sub (1:ℝ)).sqrt ha.ne'
    convert (hd t).div hs (sqrt_pos.mpr ha).ne' using 1
    field_simp
    nlinarith only [congrArg (· * (2*f' t)) (sq_sqrt ha.le)]
  have hm : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact div_nonneg (hh t (Ico_subset_Icc_self (interior_subset ht))) (by positivity)
  have he := hm (by simp : (0:ℝ) ∈ Ico 0 1) hx hx.1
  simpa [g] using (le_div_iff₀ (sqrt_pos.mpr (hp x hx))).mp he

theorem taylor_bounds (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    approxLow n x ≤ √(1-x) ∧ √(1-x) ≤ approxHigh n x := by
  rcases hx.2.eq_or_lt with he|he
  · subst x; simp [approxHigh,approxLow,central_nonneg]
  have hs : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,he⟩
  have ht : seriesN n 0 = 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [seriesN,Finset.sum_range_succ',central_zero]
  have h₁ := root_barrier (fun t => high_deriv n t) (by
    intro t ht
    rw [approxHigh,approxLow]
    have hf := mul_nonneg (central_nonneg n) (pow_nonneg ht.1 n)
    linarith only [hf]) hs
  have h₂ := root_barrier (fun t => (low_deriv n t).neg) (by
    intro t ht
    change 0 ≤ _ + -approxLow _ _
    rw [approxLow]
    have hf := mul_nonneg (sub_nonneg.mpr ht.2)
      (mul_nonneg (central_nonneg n) (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ht.1 (n-1))))
    linarith only [hf]) hs
  simp only [Pi.neg_apply,approxHigh,approxLow,ht,zero_pow hn.ne',mul_zero,add_zero,
    sub_zero,mul_one,neg_mul,one_mul,neg_le_neg_iff] at h₁ h₂
  exact ⟨h₂,h₁⟩

theorem taylor_error (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    |√(1-x) - approxLow n x| ≤ central n := by
  obtain ⟨hu,hv⟩ := taylor_bounds hn hx
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  rw [approxHigh] at hv
  exact (sub_le_iff_le_add'.mpr hv).trans
    (mul_le_of_le_one_right (central_nonneg _) (pow_le_one₀ hx.1 hx.2))

end Defect
end Kitaev
