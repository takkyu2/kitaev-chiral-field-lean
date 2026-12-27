module

public import Chiral.RibbonLogical

/-!
# Logical columns and operator norm on the full spin band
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

variable {M : M3} {c : Triad d} {i j : Fin 3}

theorem Basis3.coefficient (h : Basis3 P c) (M : M3) (i : Fin 3) (k : d) :
    (act (logical c M) (c i)).ofLp k =
      ∑ j : Fin 3, (c j).ofLp k * M j i := by
  have he : logical c M * columns c = columns c * M := by
    rw [logical,Matrix.mul_assoc,h.gram,Matrix.mul_one]
  exact congrArg (fun A => A k i) he

theorem column_estimate (hv : ‖v‖ = 1) (X : Op d) :
    ‖X * pure v‖ ≤ ‖act X v‖ := by
  rw [← act_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [act_mul,act_pure,map_smul,norm_smul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [hv,one_mul] using norm_inner_le_norm (𝕜 := ℂ) v u

theorem Basis3.estimate_op (h : Basis3 P c) (ht : ∀ i, ‖act X (c i) - act Y (c i)‖ ≤ ε) :
    ‖(X-Y)*P‖ ≤ 3*ε := by
  rw [← h.total,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  have hb (i : Fin 3) : ‖(X-Y)*pure (c i)‖ ≤ ε :=
    (column_estimate (h.normal i) _).trans (by rw [act_sub]; exact ht i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

omit [DecidableEq d] in
theorem Basis3.right (h : Basis3 P c) (M : M3) : logical c M * P = logical c M := by
  rw [← h.logical_one,← h.logical_mul,mul_one]

omit [DecidableEq d] in
theorem Basis3.left (h : Basis3 P c) (M : M3) : P * logical c M = logical c M := by
  rw [← h.logical_one,← h.logical_mul,one_mul]

end Ribbon
end Kitaev
