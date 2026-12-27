module

public import Chiral.BellDrift
public import Chiral.GapOverlap

/-!
# The leakage of a smooth spectral multiplier through the top edge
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
variable {K U V Q : Op d} {D : Frame d}

theorem cross_filtered (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hs : g ≤ E H 4-E H 3) {f : ℝ → ℝ} (hr : 0 ≤ r) (he : ∀ x, g ≤ x → |f x| ≤ r) (A : Op d) :
    ‖(1-band F)*act H F f A*band F‖ ≤ 3*(r*‖A‖) := by
  apply bottom_cols (by omega)
  intro i hi
  let w := fun j : Idx d => if j.val < 3 then 0 else f (val H j-val H i)
  have hw : ‖spectral F w‖ ≤ r := by
    apply spectral_le _ hr
    intro j
    unfold w
    split
    · rwa [abs_zero]
    next hj => exact he _ (apart hh hs hi hj)
  have hx : (1-band F)*act H F f A * pure (F i) = spectral F w * A * pure (F i) := by
    have hv (j : Idx d) : pure (F j) * ((1-band F)*act H F f A * pure (F i)) =
        w j • (pure (F j)*A*pure (F i)) := by
      rw [← mul_assoc,← mul_assoc,mul_sub,mul_one,mul_first]
      unfold w
      split
      · rw [sub_self,zero_mul,zero_mul,zero_smul]
      rw [sub_zero,sandwich hh hf (block_r hh hf j) (block_l hf i)]
    have hm := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hv j)
    rw [← Finset.sum_mul,sum_pure,one_mul] at hm
    simpa only [spectral,Finset.sum_mul,Matrix.smul_mul] using hm
  rw [hx]
  exact (proj_right (pure_proj _ _) _).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))

theorem drift_residual (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hg : 0 < g) (hs : g ≤ E H 4-E H 3) (hb : 0 < b) (A : Op d) :
    ‖(1-band F)*(A + bracket H (drift H F b A))*band F‖ ≤ 3*(bell b g*‖A‖) := by
  rw [drift_linear hh hf]
  apply cross_filtered hd hh hf hs (bell_pos _ _).le
  intro x hx
  rw [abs_of_pos (bell_pos _ _),bell,bell,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hg.le hx _) (neg_nonpos.mpr hb.le)

end Thermal
end Kitaev
