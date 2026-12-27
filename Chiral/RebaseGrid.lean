module

public import Chiral.Green

/-!
# Rebasing the three hopping terms by exact permutations of the periodic grid
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

def rebase (a : Axis) : Cell L → Cell L :=
  ![fun k => (-k.1, k.2-k.1),fun k => (k.1-k.2,-k.2),id] a

omit [NeZero L] in
theorem rebase_invol (a : Axis) : Function.Involutive (rebase (L := L) a) := by
  rintro ⟨r,s⟩
  fin_cases a <;> simp [rebase]

theorem amp_rebase (a : Axis) (k : Cell L) :
    amplitude (rebase a k) = amplitude k * star (wave (offset L a) k) := by
  have he (i : ZMod L) : root i * conj (root i) = 1 := by
    rw [← Complex.star_def,← root_neg,← root_add,add_neg_cancel,root_zero]
  fin_cases a
  · simp [rebase,amplitude,offset,wave,sub_eq_add_neg,root_add,root_neg,add_mul,he]
    ring
  · simp [rebase,amplitude,offset,wave,sub_eq_add_neg,root_add,root_neg,add_mul,he]
    ring
  simp [rebase,amplitude,offset,wave]

theorem band_rebase (a : Axis) (k : Cell L) : bandSq (rebase a k) = bandSq k := by
  change ‖amplitude _‖^2 = ‖amplitude k‖^2
  rw [amp_rebase,norm_mul,norm_star,wave_norm,mul_one]

theorem amp_square (k : Cell L) : ∑ a, amplitude (rebase a k) = (bandSq k : ℂ) := by
  simp only [amp_rebase,← Finset.mul_sum,← star_sum]
  have hh : ∑ a, wave (offset L a) k = amplitude k := by
    simp [Fin.sum_univ_three,offset,wave,amplitude]
    ring
  rw [hh,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem amp_sum (L : ℕ) [NeZero L] (x : ℝ) :
    3 * ∑ k : Cell L, amplitude k * weight x k =
       ∑ k : Cell L, (bandSq k:ℂ) * weight x k := by
  have h (a : Axis) : ∑ k : Cell L, amplitude (rebase a k) * weight x k =
      ∑ k : Cell L, amplitude k * weight x k := by
    have he (k : Cell L) : weight x (rebase a k) = weight x k := by rw [weight,weight,band_rebase]
    trans ∑ k : Cell L, amplitude (rebase a k) * weight x (rebase a k)
    · simp only [he]
    exact Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a))
      (fun k : Cell L => amplitude k * weight x k)
  simp_rw [← amp_square,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [h,Axis]

end Defect
end Kitaev
