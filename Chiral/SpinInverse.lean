module

public import Chiral.CutForm

/-!
# Volume-uniform quantitative control of both physical star resolvents
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid Paths FluxBound Majorana Wick Coupled Patch Matter
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L] {g : Gauge L}

theorem right_norm {T R P : Op d} {e : ℝ} (he : 0 < e) (ht : e • (1:Op d) ≤ T)
    (hp : IsStarProjection P) (hi : T * R = P) : ‖R‖ ≤ e⁻¹ := by
  obtain ⟨hh,hb⟩ := inverse_control he ht
  have hr : T⁻¹ * P = R := by
    rw [← hi,← mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hh.isUnit),one_mul]
  rw [← hr]
  exact (norm_mul_le _ _).trans ((mul_le_mul hb (Swap.proj_norm hp) (norm_nonneg _)
    (by positivity)).trans_eq (mul_one _))

theorem physical_inverse (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) {i : Site L} {f : Site L → ℝ} (hf : Silent i f) (a : Axis) :
    ‖termR (pivot g f i) (fixedRay g i) a‖ ≤ 100000/21904 ∧
    ‖fixedRay g i a‖ ≤ 100000/21904 := by
  have hs : 29 ≤ L := le_trans (by norm_num : 29 ≤ (2:ℕ)^246) hL
  have hh := physical_system hL hl hg hp hf
  have hx := right_norm (by norm_num) (price_lower hs hl hg hp i a) (sector_proj _) (hh.solveR a)
  rw [inv_div] at hx
  exact ⟨hx,(hh.termR_norm a).symm.trans_le hx⟩

open Frequency

theorem value_bound (hL : 2^246 ≤ L) (hl : Even L) (hg : nflux g = 0)
    (hp : periodic g) {P : Obs L} (hP : VacuumBlock g 1 1 P)
    {i : Site L} {f : Site L → ℝ} (hf : Silent i f) : |2 * spinValue g P f i| ≤ 46384 := by
  have hs : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hL
  have h := physical_system hL hl hg hp hf
  have hr := average_state hP.1 hP.2.1
  have hc := link_clifford (rail_legs hp) hs i
  have ht := h.certify (s := 1927/100) (r := 88) (u := 152) (v := 0)
    (t := 100000/21904) (c₀ := 0) (ε := 0) (w := 1) (z := 1) hr hc zero_le_one zero_le_one
    (by norm_num) (by norm_num) le_rfl (fun a => (physical_inverse hL hl hg hp hf a).1)
    (fun _ => 0) (fun _ => 0) (h.zero_trial hr hc) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Wick.gram,mean]) (by simp [angular,Wick.gram,mean,Wick.scalar])
  rw [sub_zero] at ht
  rw [spinValue,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht]

end Defect
end Kitaev
