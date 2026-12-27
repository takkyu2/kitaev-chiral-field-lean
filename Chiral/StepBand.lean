module

public import Chiral.StepCost

/-!
# Finite-step band transport with no choice of differentiable eigenvectors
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

theorem step_cross (hp : IsStarProjection P) (hu : star U = -U) (ha : ‖H‖ ≤ b)
    (hv : ‖V‖ ≤ b*t) (hw : ‖U‖ ≤ b*t)
    (he : ‖(1-P)*(V + bracket H U)*P‖ ≤ s*t) :
    ‖(1-P)*(flow U 1 (H+V) - H)*P‖ ≤ s*t + quadraticBill b*t^2 := by
  have hrest := flow_rest hu ha hv hw
  let R := flow U 1 (H+V) - H - (V + bracket H U)
  have ht := (proj_right hp ((1-P)*R)).trans ((proj_left hp.one_sub R).trans hrest)
  unfold R at ht
  rw [mul_sub (1-P) _ (V + _),sub_mul] at ht
  rw [add_comm (s*t)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht he)

open NormedSpace in
theorem step_band (hd : 4 ≤ Fintype.card d) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (hk : (H+V).IsHermitian) (hD : Diagonalizes (H+V) D) (hg : 0 < g)
    (hs : g ≤ E H 4-E H 3) (hK : E (H+V) 3 < E (H+V) 4)
    (hu : star U = -U) (ha : ‖H‖ ≤ b)
    (hv : ‖V‖ ≤ b*t) (hw : ‖U‖ ≤ b*t)
    (he : ‖(1-band F)*(V + bracket H U)*band F‖ ≤ s*t)
    (ht : 24 * (linearBill b*t) ≤ g) :
    ‖band D - dress (exp U) (band F)‖ ≤ 24/g * (s*t + quadraticBill b*t^2) := by
  have hc := step_cross (band_proj F) hu ha hv hw he
  have hl := flow_diff hu ha hv hw
  rw [flow_dress hu,one_smul] at hc hl
  have hx : exp U ∈ unitary (Op d) := by simpa only [one_smul] using exp_unit hu 1
  have hy := dress_herm (star (exp U)) hk
  obtain ⟨B,hB⟩ := eigenbasis_exists hy
  have hb := gap_close hd hh hf hy hB hg hs
    ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 24)).trans ht)
  rw [band_covariant (star_unit hx) hk hD hB hK] at hb
  rw [← norm_dress (star_unit hx),dress_sub,dress_cancel' hx]
  exact hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end Thermal
end Kitaev
