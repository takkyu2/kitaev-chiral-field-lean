module

public import Chiral.EnterPlan
public import Chiral.Route

/-!
# Two-sided affine comparisons for ordered physical energies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

theorem upper_affine (hh : H.IsHermitian) (hk : K.IsHermitian) (ha : 0 ≤ a)
    (hd : k+1 ≤ Fintype.card d) (h : K ≤ a • H+b • (1:Op d)) :
    E K (k+1) ≤ a * E H (k+1) + b := by
  obtain ⟨F,hf⟩ := eigenbasis_exists hh
  apply upper_by_subspace hk (cut_proj F (k+1)) (by rw [cut_rank _ hd]; omega)
  apply (compress_mono h (cut_hermitian _ _)).trans
  rw [mul_add,add_mul,compress_scalar (cut_proj _ _),Matrix.mul_smul,Matrix.smul_mul,
    add_smul,mul_smul]
  exact add_le_add_left (smul_le_smul_of_nonneg_left (hf.upper hh hd) ha) _

theorem lower_affine (hh : H.IsHermitian) (hk : K.IsHermitian) (ha : 0 ≤ a)
    (hd : k+1 ≤ Fintype.card d) (h : a • H+b • (1:Op d) ≤ K) :
    a * E H (k+1) + b ≤ E K (k+1) := by
  obtain ⟨F,hf⟩ := eigenbasis_exists hh
  apply lower_by_subspace hk (cut_proj F k) (by rw [cut_rank _ (by omega)]; omega) hd
  have hp := (cut_proj F k).one_sub
  apply le_trans _ (compress_mono h (isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint))
  rw [mul_add,add_mul,compress_scalar hp,Matrix.mul_smul,Matrix.smul_mul,add_smul,mul_smul]
  exact add_le_add_left (smul_le_smul_of_nonneg_left (hf.lower hh k) ha) _

theorem scalar_level (hh : H.IsHermitian) (hk : K.IsHermitian) (hd : k+1 ≤ Fintype.card d)
    (he : K = a • H+b • (1:Op d)) (ha : 0 ≤ a) : E K (k+1) = a * E H (k+1) + b :=
  le_antisymm (upper_affine hh hk ha hd he.le) (lower_affine hh hk ha hd he.ge)

theorem related_levels {L : ℕ} [NeZero L] {A H : Obs L} (h : Related A H)
    (ha : A.IsHermitian) (hh : H.IsHermitian) :
    ∃ b : ℝ, ∀ k : ℕ, k+1 ≤ Fintype.card (Space L) → E A (k+1) = E H (k+1)+b := by
  obtain ⟨U,hu,z,hz,he⟩ := h
  refine ⟨z.re,fun k hd => ?_⟩
  rw [← E_dress hu A,← one_mul (E H _)]
  apply scalar_level hh (dress_herm _ ha) hd _ zero_le_one
  rw [he,one_smul,← Complex.coe_smul,Complex.conj_eq_iff_re.mp hz]

end FinalStep
end Kitaev
