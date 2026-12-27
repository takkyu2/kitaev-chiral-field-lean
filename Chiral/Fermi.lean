module

public import Chiral.BellEdges
public import Chiral.LocalSum

/-!
# Clustering from a Gaussian frequency selector without a principal value
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

def ad (B : Op d) : Op d →L[ℂ] Op d :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B - LinearMap.mulRight ℂ B)

theorem ad_apply (B A : Op d) : ad B A = bracket B A := rfl

theorem fermi_bound (hp : IsStarProjection P) (hr : ‖P * (X-A)‖ ≤ s)
    (hc : ‖X * P‖ ≤ s) (B : Op d) :
    ‖P * (A*B) * P‖ ≤ ‖bracket B X‖ + 2*s*‖B‖ := by
  have hv : ‖P * (X-A) * B * P‖ ≤ s * ‖B‖ := by
    apply (norm_mul_le _ _).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (Swap.proj_norm hp)).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  have hw : ‖P * B * (X * P)‖ ≤ ‖B‖ * s := by
    apply (norm_mul_le _ _).trans
    exact mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Swap.proj_norm hp))) hc (norm_nonneg _) (norm_nonneg _)
  rw [show P * (A*B) * P = P * B * (X * P) - P * bracket B X * P -
    P * (X-A) * B * P by unfold bracket; noncomm_ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hw (Swap.compress_norm hp _))) hv).trans_eq (by ring))

theorem fermi (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3) (hb : 0 < b) (hu : 0 < u)
    (hs : 0 ≤ s) (h : ∀ t, ‖bracket B (evolve H t A)‖ ≤ s * exp (v*|t|-r)) :
    ‖band F * (A*B) * band F‖ ≤ (1+b) * (2*s * exp (2*b*v^2-r) * (u+g)) +
        2 * price H F b g u A * ‖B‖ := by
  apply (fermi_bound (band_proj F) (low_left hd hh hf hg hgap hb hu A)
    (low_right hd hh hf hg hgap hb hu A) B).trans
  exact add_le_add_left (smear_light hh hf hb (ad B) hs (by positivity) h) _

def removeMean (R A : Op d) := A - mean R A • (1:Op d)

theorem remove_norm [Nonempty d] (hr : State X) (A : Op d) :
    ‖removeMean X A‖ ≤ 2*‖A‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one,two_mul]
  exact add_le_add_right (norm_mean_le hr _) _

theorem remove_band {R : Op d} {z : ℂ} (hr : InBand F R)
    (hs : ‖band F * A * band F - z • band F‖ ≤ s) :
    ‖band F * removeMean R A * band F‖ ≤ 2*s := by
  have he := Physical.compress_expect (band_proj F) hr.1 hr.2 hs
  rw [removeMean,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,band_sq,two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z • band F) _).trans
  apply add_le_add hs
  rw [norm_sub_rev,← sub_smul,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Swap.proj_norm (band_proj _))).trans he

theorem remove_mean {R : Op d} (A B : Op d) :
    mean R (removeMean R A * B) = mean R (A * B) - mean R A * mean R B := by
  rw [removeMean,sub_mul,Matrix.smul_mul,one_mul,mean_sub,mean_smul]

theorem remove_bracket (H R A : Op d) : bracket H (removeMean R A) = bracket H A := by
  rw [removeMean,bracket,bracket,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_one,one_mul,sub_sub_sub_cancel_right]

end Thermal
end Kitaev
