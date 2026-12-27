module

public import Chiral.SpatialDecay
public import Chiral.FieldBand

/-!
# Band width and local measurements for every physical profile
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {B : Triple}
variable {a b c d e g u v x y z q r τ η β M : ℝ}
variable {Q : Input} {C F : ℝ} {s : Cell L → ℝ}
open Topology FinalStep

namespace Chosen
variable (h : Chosen Q q c r τ)
include h

theorem at_profile (hL : sizeCut Q.model.drive.base Q.model.drive.mass ≤ L)
    (hl : Even L) (hd : Driven Q C τ L) (hs : Slow s) (hD : Diagonalizes (Q.path s) D) :
    0 < Q.model.drive.allRate Q.gap ∧
    E (Q.path s) 3-E (Q.path s) 1 ≤
      Q.spatialBound*Q.energy*(L:ℝ)^2*Real.exp (-(Q.spatialRate*L)) ∧
    (∀ i, Indist (band D) i (L/32) (Q.spatialBound*Real.exp (-(Q.spatialRate*L)))) ∧
    ∀ R, InBand D R → ∀ i j x y,
      ‖connected R i j x y‖ ≤ Q.spatialBound * Real.exp (-(Q.spatialRate*separation i j)) := by
  have hp : 0 < Q.gap := mul_pos (by norm_num) h.ref_pos
  have h₂ := size_ge hL
  have ha := Q.herm_path h₂ hs
  have hb := (Q.model.drive.regular h₂).hermitian hs
  have hF := scale_diag ha hb rfl h.physical_pos hD
  obtain ⟨hn,hr,hw,hi,hc⟩ := Drive.stopped h.start hl hL hp hd.1 hs hF
  refine ⟨hr,?_,fun i => (hi i).mono le_rfl (Q.spatial_local hn L),
    fun R hR i j x y => Q.spatial_correlation (norm_nonneg _) (hc R hR i j x y)⟩
  have h₅ := five_le_dim L h₂
  have hh {n : ℕ} := scale_level (n := n) ha hb rfl h.physical_pos
  rw [hh (n := 2) (by omega),hh (n := 0) (by omega),← mul_sub]
  exact (mul_le_mul_of_nonneg_left hw h.physical_pos.le).trans (h.spatial_width h₂ hn)

theorem spatial_band (hL : sizeCut Q.model.drive.base Q.model.drive.mass ≤ L)
    (hl : Even L) (hd : Driven Q C τ L) (hs : Slow s) :
    0 < Q.model.drive.allRate Q.gap ∧
      SpinBand (Q.path s) Q.energy Q.spatialRate Q.spatialBound := by
  have hh := Q.herm_path (size_ge hL) hs
  have h₄ := size_dim hL
  obtain ⟨D,hD⟩ := eigenbasis_exists hh
  obtain ⟨hr,hw,_⟩ := h.at_profile hL hl hd hs hD
  refine ⟨hr,hh,h₄,hw,⟨D,hD⟩,?_⟩
  intro F hF
  obtain ⟨_,_,hi,hc⟩ := h.at_profile hL hl hd hs hF
  exact ⟨band_proj _,cut_rank _ (k := 3) (by omega),band_nonempty _,hi,hc⟩

theorem spatial_rate (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) :
    0 < Q.spatialRate := by
  refine lt_min (h.rate_pos hd) ?_
  have hh := lt_min_iff.mp (h.rate_pos hd)
  exact lt_min (exponent_pos _ (show 0 < Q.gap from mul_pos (by norm_num) h.ref_pos)) hh.2

end Chosen

end WeakSpin
end Kitaev
