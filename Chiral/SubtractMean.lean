module

public import Chiral.BandFilter
public import Chiral.FormControl

/-!
# Subtracting a real mean before compression to the high subspace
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

omit [DecidableEq d] in
theorem real_mean (hr : State R) (hx : X.IsHermitian) :
    ((mean R X).re:ℂ) = mean R X := by
  apply Complex.conj_eq_iff_re.mp
  exact (mean_conjTranspose hr X).symm.trans (congrArg _ hx.eq)

theorem cross_stable (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hv : (1-Q)*X*Q = 0) (he : ‖P-Q‖ ≤ ε) :
    ‖(1-P)*X*P‖ ≤ 2*ε*‖X‖ := by
  have hh : (1-P)*X*P = (1-P)*X*(P-Q)+(Q-P)*(X*Q) := by
    rw [← sub_zero ((1-P)*X*P),← hv]; noncomm_ring
  rw [hh]
  apply (norm_add_le _ _).trans
  have h₁ := (norm_mul_le ((1-P)*X) (P-Q)).trans
    (mul_le_mul (proj_left hp.one_sub _) he (norm_nonneg _) (norm_nonneg _))
  have h₂ := (norm_mul_le (Q-P) (X*Q)).trans
    (mul_le_mul ((norm_sub_rev Q P).trans_le he) (proj_right hq _)
      (norm_nonneg _) ((norm_nonneg _).trans he))
  linarith

theorem subtract_mean (hp : IsStarProjection P) (hr : State R) (hs : P*R = R)
    (hx : X.IsHermitian) (ha : ‖X‖ ≤ a)
    {z : ℂ} (hz : ‖P*X*P-z • P‖ ≤ 2*ε*a) (ho : ‖(1-P)*X*P‖ ≤ 2*ε*a) :
    ∃ r : ℝ, |r| ≤ a ∧ ‖(X-r • (1:Op d))*P‖ ≤ 6*ε*a := by
  have hm := Physical.compress_expect hp hr hs hz
  have hh : ‖(mean R X-z) • P‖ ≤ 2*ε*a := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Swap.proj_norm hp)).trans hm
  refine ⟨(mean R X).re,(Complex.abs_re_le_norm _).trans ((norm_mean_le hr X).trans ha),?_⟩
  rw [← Complex.coe_smul,real_mean hr hx,
    show (X-mean R X • (1:Op d))*P =
      (1-P)*X*P+(P*X*P-z • P)-(mean R X-z) • P by
      rw [sub_mul,Matrix.smul_mul,one_mul,sub_smul,sub_mul,one_mul,sub_mul]; abel]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ho hz)) hh).trans_eq (by ring)

theorem high_error (hp : IsStarProjection P) (hx : X.IsHermitian) (hr : ‖X*P‖ ≤ a) :
    ‖X-Shell.clip (1-P) X‖ ≤ 2*a := by
  have he := clip_error hp.one_sub hx
  rw [sub_sub_cancel] at he
  exact he.trans (by gcongr)

end FinalStep
end Kitaev
