module

public import Chiral.LocalEnergy

/-!
# Local commutator energy in an arbitrary mixed state of the low band
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Excitation
open Filter Majorana Swap Shell Paths Matter Bloch Coupled Frequency Thermal
open scoped MatrixOrder

open Topology
variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P R : Op d} {F : Frame d}
variable {g u s t w : ℝ} {z : ℂ}

theorem drift (hr : InBand F R) (hw : ‖aboveFirst H * band F‖ ≤ w) (X : Op d) :
    (mean R (star X * X * aboveFirst H)).re ≤ w * ‖X‖^2 := by
  have he (A : Op d) : mean R (A * aboveFirst H) =
      mean R (A * (aboveFirst H * band F)) := by
    rw [mean_comm,mean_comm R,mean,mean]
    simp only [mul_assoc,hr.2]
  rw [he]
  apply (Complex.re_le_norm _).trans
  apply (norm_mean_le hr.1 _).trans
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_star_mul_self,← sq,mul_comm w]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

theorem dissipation (hh : H.IsHermitian) (hf : Diagonalizes H F) (hd : 4 ≤ Fintype.card d)
    (hr : InBand F R) (hg : g ≤ E H 4 - E H 3) (hw : E H 3 - E H 1 ≤ w) (X : Op d) :
    g * ((mean R (star X * X)).re - (mean R (star X * band F * X)).re) ≤
      (mean R (star X * bracket H X)).re + w * ‖X‖^2 := by
  have hl := re_mean_mono hr.1 (dress_mono (star X) (floor hh hf hg))
  rw [dress,dress,star_star,Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_one,
    sub_mul,← Complex.coe_smul,mean_smul,Complex.re_ofReal_mul,mean_sub,Complex.sub_re] at hl
  have he : star X * bracket H X =
      star X * aboveFirst H * X - star X * X * aboveFirst H := by
    rw [bracket,aboveFirst,mul_sub,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      mul_sub,Matrix.mul_smul,mul_one,sub_sub_sub_cancel_right,← mul_assoc,← mul_assoc]
  rw [he,mean_sub,Complex.sub_re]
  linarith only [hl,drift hr (narrow hh hf hd hw) X]

end Excitation
end Kitaev
