module

public import Chiral.MeshProjection

/-!
# Local measurements made with approximate band transport
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Frequency Scale Thermal Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {M : Drive} {j k n : ℕ} {g t u c b ε : ℝ}
variable {R H : Obs L} {D F : Frame (Space L)}

theorem mesh_fine (hL : 2 ≤ L) (hg : 0 < g) (hs : SlowGap (M.path : SitePath L) g)
    (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ‖low3 (atTime M L 1) - dress (convoy M g k L)
      (low3 (atTime M L 0))‖ ≤ ε := by
  have hv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hw (a : ℝ) : Tendsto (fun k : ℕ => a * (k:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hv.const_mul a
  filter_upwards [eventually_gt_atTop 0,
      (hw (24*linearBill (gateSize M g L))).eventually (gt_mem_nhds hg),
      (hw (totalError M g L)).eventually (gt_mem_nhds he)] with k hk ht hu
  exact (mesh_error hL hg hs hk (by rw [← mul_assoc]; exact ht.le)).trans hu.le

variable {P U S X : Obs L} {a : ℝ} {i : Site L}

set_option maxHeartbeats 600000 in
theorem pull_mean (hu : U ∈ unitary (Obs L)) (hp : IsStarProjection P)
    (hs : State S) (hz : P*S = S) (hr : InBand F R)
    (hd : ‖band F - dress U P‖ ≤ ε) (hi : Indist (band F) i j a)
    (hx : Local i j X) :
    ‖mean R X - mean S (dress (star U) X)‖ ≤ (2*a+4*ε)*‖X‖ := by
  obtain ⟨z,he⟩ := hi _ hx
  have hh := remove_band hr he
  let c := mean R X
  have hb : ‖X-c • (1:Obs L)‖ ≤ 2*‖X‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_one,mul_one,two_mul]
    exact add_le_add_right (norm_mean_le hr.1 _) _
  rw [norm_sub_rev] at hd
  have ht := sandwich_close (band_proj F) (near_proj hu hp) hd (X-c • (1:Obs L))
  have ha : ‖dress U P * (X-c • (1:Obs L)) * dress U P‖ =
      ‖P * dress (star U) X * P - c • P‖ := by
    rw [← norm_dress (star_unit hu),dress_mul (star_unit hu),dress_mul (star_unit hu),
      dress_cancel' hu,pull_center hu,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      hp.isIdempotentElem.eq]
  rw [ha] at ht
  rw [norm_sub_rev]
  have h₀ := (norm_nonneg _).trans hd
  apply (Physical.compress_expect hp hs hz ht).trans
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*ε))).trans_eq (by ring)

end SpinLimit
end Kitaev
