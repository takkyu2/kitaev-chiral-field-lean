module

public import Chiral.RibbonState

/-!
# The trace cost of dominating a signed functional on a matrix algebra
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

def accept (h : A.IsHermitian) : Op d :=
  ∑ i, if 0 < h.eigenvalues i then pure (h.eigenvectorBasis i) else 0

theorem accept_vec (h : A.IsHermitian) (i : d) :
    act (accept h) (h.eigenvectorBasis i) =
      if 0 < h.eigenvalues i then h.eigenvectorBasis i else 0 := by
  apply WithLp.ofLp_injective 2
  change accept h *ᵥ (h.eigenvectorBasis i).ofLp = _
  rw [accept,Matrix.sum_mulVec,Finset.sum_eq_single i]
  · split <;> simp_all [pure_action_frame]
  · intro j _ hj
    split <;> simp [pure_action_frame,hj]
  · simp

theorem accept_proj (h : A.IsHermitian) : IsStarProjection (accept h) := by
  constructor
  · apply frame_ext h.eigenvectorBasis
    intro i
    have he : act (accept h * accept h) (h.eigenvectorBasis i) =
        act (accept h) (h.eigenvectorBasis i) := by
      rw [act_mul,accept_vec]
      split <;> simp_all [accept_vec]
    exact congrArg WithLp.ofLp he
  · simp only [IsSelfAdjoint,accept,star_sum,apply_ite star,
      show ∀ j : d, star (pure (h.eigenvectorBasis j)) = pure (h.eigenvectorBasis j) from
        fun _ => pure_hermitian _,star_zero]

theorem mass_eq (h : A.IsHermitian) :
    (mean A (accept h)).re = ∑ i, ‖positiveCols h i‖^2 := by
  have he := (accept_proj h)
  have hp : star (accept h) * accept h = accept h := by
    rw [he.isSelfAdjoint.star_eq,he.isIdempotentElem.eq]
  rw [← hp]
  rw [expansion h,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hv := positiveCols_sq h 1 i
  rw [act_one,act_one] at hv
  rw [Complex.re_ofReal_mul,act_sq,accept_vec,hv]
  split
  next hp => rw [max_eq_left hp.le]
  next hn => simp [max_eq_right (not_lt.mp hn)]

theorem mass_le (h : A.IsHermitian) (he : 0 ≤ ε) (hδ : ∀ X, ‖mean A X‖ ≤ ε * ‖X‖) :
    ∑ i, ‖positiveCols h i‖^2 ≤ ε := by
  rw [← mass_eq]
  apply (Complex.re_le_norm _).trans
  exact (hδ _).trans (mul_le_of_le_one_right he (IsStarProjection.norm_le _ (accept_proj h)))

end Ribbon
end Kitaev
