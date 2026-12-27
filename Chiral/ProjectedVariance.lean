module

public import Chiral.FieldWick

/-!
# Variance of the part of a local excitation that stays in the band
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

theorem mean_square (hr : State R) (X : Op d) :
    (mean R (star X * X)).re ≤ ‖X‖^2 := by
  apply (Complex.re_le_norm _).trans
  exact (norm_mean_le hr _).trans (by rw [CStarRing.norm_star_mul_self,sq])

theorem centered (hr : InBand F R) (X : Op d) :
    (mean R (star (band F * removeMean R X * band F) *
        (band F * removeMean R X * band F))).re =
    (mean R (star X * band F * X)).re - ‖mean R X‖^2 := by
  let P := band F
  let B := P * X * P
  have hp : star P = P := band_hermitian F
  have he : P*P = P := band_sq F
  have hb : P*B = B := by rw [show B = P * X * P from rfl,← mul_assoc,← mul_assoc,he]
  have hc : star B * P = star B := by
    have h := congrArg star hb
    rwa [star_mul,hp] at h
  have hm : mean R B = mean R X := hr.1.compress (band_hermitian F) hr.2 _
  have hs : mean R (star B) = star (mean R X) :=
    (mean_conjTranspose hr.1 B).trans (congrArg star hm)
  have hv : mean R (star B * B) = mean R (star X * P * X) := by
    rw [← hr.1.compress (band_hermitian F) hr.2 (star X * P * X)]
    change mean R (star (P*X*P)*(P*X*P)) = mean R (P*(star X*P*X)*P)
    rw [star_mul,star_mul,hp]
    simp only [← mul_assoc]
    rw [mul_assoc _ P P,he]
  have hx : band F * removeMean R X * band F = B - mean R X • P := by
    rw [removeMean,mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,band_sq]
  rw [hx,star_sub,star_smul,hp,sub_mul,mul_sub,mul_sub,Matrix.mul_smul,hc,
    Matrix.smul_mul,hb,Matrix.mul_smul,Matrix.smul_mul,he,mean_sub,mean_sub,mean_sub,
    hv,mean_smul,hs,mean_smul,hm,mean_smul,mean_smul,mean_proj hr.1 hr.2]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [mul_comm]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem overlap (hr : InBand F R) (hs : ‖band F * X * band F - z • band F‖ ≤ s) :
    (mean R (star X * band F * X)).re ≤ ‖mean R X‖^2 + (2*s)^2 := by
  have hh := (mean_square hr.1 _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (remove_band hr hs) 2)
  rw [centered hr] at hh
  exact sub_le_iff_le_add'.mp hh

end Excitation
end Kitaev
