module

public import Chiral.Microscopic

/-!
# Reflection of one field component by transposition of the full spin matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L]

/-- Change the sign of the field component coupled to the imaginary Pauli matrix. -/
def reflectY (h : Triple) : Triple := fun a => if a = 1 then -(h a) else h a

def mirror (Q : Input) : Input := { Q with h := reflectY Q.h, κ := -Q.κ }

theorem sigma_transpose (i : Site L) (a : Axis) :
    (σ i a)ᵀ = if a = 1 then -(σ i a) else σ i a := by
  ext s t
  rw [transpose_apply,← (σ_hermitian i a).eq,conjTranspose_apply,(σ_hermitian i a).eq]
  fin_cases a <;> simp [σ_apply,phase] <;> split_ifs <;> simp

theorem pair_transpose {i j : Site L} (h : i ≠ j) (a : Axis) :
    (pair (i,j) a)ᵀ = pair (i,j) a := by
  change (σ i a * σ j a)ᵀ = σ i a * σ j a
  rw [transpose_mul,sigma_transpose,sigma_transpose]
  split <;> simpa only [neg_mul,mul_neg,neg_neg] using (σ_commute h.symm a a).eq

theorem triple_transpose (hL : 2 ≤ L) (i : Site L) (a : Axis) :
    (tripleSpin i a)ᵀ = -(tripleSpin i a) := by
  have hv := (triple_reflect hL i a).herm.eq
  simp only [tripleSpin,conjTranspose_mul,(σ_hermitian _ _).eq] at hv
  rw [tripleSpin,transpose_mul,transpose_mul,sigma_transpose,sigma_transpose,sigma_transpose,
    ← hv]
  fin_cases a <;> norm_num [Axis,Fin.reduceFinMk,neg_mul,mul_neg]

theorem spinH_transpose (hL : 2 ≤ L) (Q : Input) :
    (Q.H L)ᵀ = (mirror Q).H L := by
  have hp (p : Cell L) (a b : Axis) : (pair (bond L p a) b)ᵀ = pair (bond L p a) b :=
    pair_transpose (by simp) b
  have hs (i : Site L) (a : Axis) :
      ((Q.h a:ℂ) • σ i a)ᵀ = ((reflectY Q.h a):ℂ) • σ i a := by
    rw [transpose_smul,sigma_transpose,reflectY]
    split <;> simp
  simp only [Input.H,mirror,spinH,H,chirality,transpose_sub,transpose_add,transpose_neg,
    transpose_sum,hs,transpose_smul,hp,triple_transpose hL,Finset.sum_neg_distrib,
    Complex.ofReal_neg,neg_smul,smul_neg]

theorem mirror_levels (hL : 2 ≤ L) (Q : Input) :
    levels ((mirror Q).H L) = levels (Q.H L) := by
  rw [← spinH_transpose hL,levels,levels,charpoly_transpose]

end Claim
end Kitaev
