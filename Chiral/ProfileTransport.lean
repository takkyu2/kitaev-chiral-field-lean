module

public import Chiral.ProfileRoad
public import Chiral.FieldTransport

/-!
# Two-sided quasi-locality for a path stopped independently in every cell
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

open Continuation Effective Claim
variable {j : unitInterval} {A : unitInterval → Obs L}

namespace Input
def profile (Q : Input) (s : Cell L → ℝ) :=
  profileRoad Q Q.model.ax Q.model.ay Q.model.mass Q.response s
end Input

namespace Range
variable (h : Range Q q)
include h

theorem on_profile (s : Cell L → ℝ) (j : unitInterval) :
    Q.profile s j = Q.path (stopTime s j) :=
  h.all_ramps _

theorem profile_herm (hL : 2 ≤ L) (hs : Slow s) (j : unitInterval) :
    (Q.profile s j).IsHermitian := by
  rw [h.on_profile]
  exact Q.herm_path hL (stop_slow hs j)

theorem norm_profile (hL : 2 ≤ L) (hs : Slow s)
    (hD : Diagonalizes (Q.profile s j) D) :
    Diagonalizes (uniform (capped Q.model.drive.path s) j) D := by
  rw [h.on_profile] at hD
  have hh := stop_slow hs j
  exact scale_diag (Q.herm_path hL hh) ((Q.model.drive.regular hL).hermitian hh)
    rfl h.physical_pos hD

theorem profile_follows (hL : 2 ≤ L) (hs : Slow s)
    (hf : Follows (uniform (capped Q.model.drive.path s)) A Q.budget) :
    Follows (Q.profile s) A Q.budget :=
  ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,fun i _ _ hD hF =>
    hf.2.2.2.2 i _ _ (h.norm_profile hL hs hD) (h.norm_profile hL hs hF)⟩

theorem profile_reference (hL : 2 ≤ L) (hs : Slow s)
    (hD : Diagonalizes (Q.profile s 0) D) :
    Diagonalizes (exactH L Q.model.ax Q.model.ay Q.model.mass) D := by
  have he : Q.profile s 0 = Q.road L 0 := profile_start hs
  rw [he] at hD
  have hh := h.norm_road hL hD
  rwa [Q.reference] at hh

end Range

theorem Chosen.profile_transport (h : Chosen Q q c r τ) (hL : 2 ≤ L)
    (hd : Driven Q C τ L) (hs : Slow s) : ∃ A, Follows (Q.profile s) A Q.budget := by
  have hg : 0 < Q.gap := mul_pos (by norm_num) h.ref_pos
  obtain ⟨A,hA⟩ := along hL ((Q.model.drive.regular hL).capped hs) hg (hd.1.capped hs)
  exact ⟨A,h.profile_follows hL hs hA⟩

end WeakSpin
end Kitaev
