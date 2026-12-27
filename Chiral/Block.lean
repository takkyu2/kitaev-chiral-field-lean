module

public import Chiral.Growth

/-!
# Elimination of a scalar off-diagonal block without a choice of square root
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {Y : Op ι}

theorem norm_det_unitary (hy : Y ∈ unitary (Op ι)) : ‖Y.det‖ = 1 := by
  have h := congrArg (fun A : Op ι => ‖A.det‖) hy.1
  simp only [star_eq_conjTranspose,det_mul,det_conjTranspose,norm_mul,norm_star,
    det_one,norm_one] at h
  nlinarith [norm_nonneg Y.det]

theorem block_swap_unit :
    fromBlocks (0 : Op ι) 1 1 (0 : Op ι) ∈ unitary (Op (ι ⊕ ι)) := by
  constructor <;> simp [star_eq_conjTranspose,fromBlocks_conjTranspose,
    fromBlocks_multiply,fromBlocks_one]

theorem det_smul_ne {t : ℝ} (ht : t ≠ 0) :
    (t • (1 : Op ι)).det ≠ 0 := by
  rw [← Complex.coe_smul,det_smul,det_one,mul_one]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)

/-- A Schur formula in norm with a scalar top-right block. -/
theorem det_off_block {t : ℝ} (ht : t ≠ 0) (A C D : Op ι) :
    ‖(fromBlocks A (t • 1) C D).det‖ = ‖(D*A - t • C).det‖ := by
  let F := fromBlocks (0 : Op ι) (t • (1 : Op ι)) 1 (-A)
  have hf : ‖F.det‖ = ‖(t • (1 : Op ι)).det‖ := by
    rw [← mul_one ‖F.det‖,← norm_det_unitary (block_swap_unit (ι := ι)),← norm_mul,← det_mul]
    simp [F,fromBlocks_multiply]
  have he : fromBlocks A (t • 1) C D * F =
      fromBlocks (t • 1) 0 D (-(D*A - t • C)) := by
    simp [F,fromBlocks_multiply,sub_eq_add_neg]
  have hh := congrArg (fun M : Op (ι ⊕ ι) => ‖M.det‖) he
  simp only [det_mul,norm_mul,hf,det_fromBlocks_zero₁₂,det_neg,norm_pow,norm_neg,
    norm_one,one_pow,one_mul] at hh
  exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr (det_smul_ne ht)))
    (hh.trans (mul_comm _ _))

theorem twice_unit (hy : Y ∈ unitary (Op ι)) : twice Y ∈ unitary (Op (ι ⊕ ι)) := by
  constructor <;> simp [twice,star_eq_conjTranspose,fromBlocks_conjTranspose,
    fromBlocks_multiply,show Yᴴ*Y = 1 from hy.1, show Y*Yᴴ = 1 from hy.2,fromBlocks_one]

omit [Fintype ι] [DecidableEq ι] in
theorem twice_smul (z : ℂ) (Y : Op ι) : twice (z • Y) = z • twice Y := by
  simp [twice,fromBlocks_smul]

theorem twist_polar_unit {z : ℂ} (hz : ‖z‖ = 1) (hy : Y ∈ unitary (Op ι)) :
    z • Y ∈ unitary (Op ι) := by
  simpa [Matrix.smul_mul] using (unitary (Op ι)).mul_mem (scalar_unitary hz) hy

end FluxBound
end Kitaev
