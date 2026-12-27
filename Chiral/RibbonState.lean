module

public import Chiral.Spin

/-!
# Auxiliary vector columns for the positive part of a difference of states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

abbrev Ket (d : Type) := EuclideanSpace ℂ d
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

abbrev act (A : Op d) : Ket d →L[ℂ] Ket d := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) A

theorem act_norm (A : Op d) : ‖act A‖ = ‖A‖ := rfl

theorem act_mul (A B : Op d) (v : Ket d) : act (A * B) v = act A (act B v) := by
  rw [act,map_mul]
  rfl

theorem act_one (v : Ket d) : act (1 : Op d) v = v := by rw [act,map_one]; rfl

theorem act_adj (X : Op d) (u v : Ket d) :
    inner ℂ (act X u) v = inner ℂ u (act (star X) v) := by
  unfold act
  rw [map_star]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem act_sq (X : Op d) (v : Ket d) :
    (mean (pure v) (star X * X)).re = ‖act X v‖^2 := by
  rw [mean_pure]
  change (inner ℂ v (act (star X * X) v)).re = _
  rw [act_mul,← act_adj,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem expansion (h : A.IsHermitian) (X : Op d) :
    mean A X = ∑ i, (h.eigenvalues i : ℂ) * mean (pure (h.eigenvectorBasis i)) X := by
  have he (i : d) : A * pure (h.eigenvectorBasis i) =
      (h.eigenvalues i : ℂ) • pure (h.eigenvectorBasis i) := by
    unfold pure
    rw [mul_vecMulVec,h.mulVec_eigenvectorBasis]
    ext s t
    simp [vecMulVec,Complex.real_smul,mul_assoc]
  calc
    _ = mean (A * ∑ i, pure (h.eigenvectorBasis i)) X := by rw [sum_pure,mul_one]
    _ = _ := by simp [mean,Finset.mul_sum,he,Finset.sum_mul,trace_sum]

def positiveCols (h : A.IsHermitian) (i : d) : Ket d :=
  (Real.sqrt (max (h.eigenvalues i) 0) : ℂ) • h.eigenvectorBasis i

theorem positiveCols_sq (h : A.IsHermitian) (X : Op d) (i : d) :
    ‖act X (positiveCols h i)‖^2 =
      max (h.eigenvalues i) 0 * ‖act X (h.eigenvectorBasis i)‖^2 := by
  rw [positiveCols,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (le_max_right _ _)]

theorem positiveCols_bound (h : A.IsHermitian) (X : Op d) :
    (mean A (star X * X)).re ≤ ∑ i, ‖act X (positiveCols h i)‖^2 := by
  rw [expansion h,Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.re_ofReal_mul,act_sq,positiveCols_sq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

end Ribbon
end Kitaev
