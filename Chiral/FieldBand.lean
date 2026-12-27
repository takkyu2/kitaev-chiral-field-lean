module

public import Chiral.FieldGap
public import Chiral.DecayScale

/-!
# Exponential splitting and local estimates for the full physical spin model
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep

namespace Chosen
variable (h : Chosen Q q c r τ)
include h

theorem estimates (hL : sizeCut Q.model.drive.base Q.model.drive.mass ≤ L)
    (hl : Even L) (hd : Driven Q C τ L) (hD : Diagonalizes (Q.H L) D) :
    0 < Q.rate ∧
    E (Q.H L) 3-E (Q.H L) 1 ≤ Q.bound*Q.energy*(L:ℝ)^2*Real.exp (-(Q.rate*L)) ∧
    (∀ i, Indist (band D) i (L/32) (Q.bound*Real.exp (-(Q.rate*L)))) ∧
    ∀ R, InBand D R → ∀ i j x y,
      ‖connected R i j x y‖ ≤ Q.bound * Real.exp (-(Q.rate*separation i j)) := by
  have hp : 0 < Q.gap := mul_pos (by norm_num) h.ref_pos
  have h₂ := size_ge hL
  obtain ⟨_,hn,hr,_,hw,hi,hc⟩ := Drive.reduce h.start hl hL hp hd.1 (h.norm_diag h₂ hD)
  refine ⟨hr,?_,fun i => (hi i).mono le_rfl (Q.decay_le hn L),?_⟩
  · rw [h.physical_width h₂]
    exact (mul_le_mul_of_nonneg_left hw h.physical_pos.le).trans (h.width_le h₂ hn)
  intro R hR i j x y
  exact (hc R hR i j x y).trans (mul_le_mul_of_nonneg_right Q.bound_front (Real.exp_pos _).le)

theorem spin_band (hL : sizeCut Q.model.drive.base Q.model.drive.mass ≤ L)
    (hl : Even L) (hd : Driven Q C τ L) :
    0 < Q.rate ∧ SpinBand (Q.H L) Q.energy Q.rate Q.bound := by
  have hh := Q.herm (size_ge hL)
  have h₄ := size_dim hL
  obtain ⟨D,hD⟩ := eigenbasis_exists hh
  obtain ⟨hr,hw,_⟩ := h.estimates hL hl hd hD
  refine ⟨hr,hh,h₄,hw,⟨D,hD⟩,?_⟩
  intro F hF
  obtain ⟨_,_,hi,hc⟩ := h.estimates hL hl hd hF
  exact ⟨band_proj _,cut_rank _ (k := 3) (by omega),band_nonempty _,hi,hc⟩

theorem rate_pos (hd : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → Driven Q C τ L) :
    0 < Q.rate := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hd
  let m := sizeCut Q.model.drive.base Q.model.drive.mass
  let L := 2*(n+m+1)
  have hL : 0 < L := by unfold L; omega
  let : NeZero L := ⟨hL.ne'⟩
  have ht : Even L := even_two_mul _
  have hs : m ≤ L := by unfold L; omega
  exact (h.spin_band hs ht (hn L (by unfold L; omega) ht)).1

end Chosen

end WeakSpin
end Kitaev
