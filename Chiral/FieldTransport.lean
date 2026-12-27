module

public import Chiral.FieldRamp

/-!
# Continuous quasi-local spectral transport for the simultaneous physical perturbation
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
open Continuation
variable {m : ℝ} {T : SitePath L} {A : unitInterval → Obs L}

namespace Input
variable (Q : Input)

def budget := pathCost Q.model.drive.bill Q.gap
def response := Q.model.drive.second
def road (L : ℕ) [NeZero L] :=
  homotopy Q Q.model.ax Q.model.ay Q.model.mass Q.response L

theorem budget_nn (n : ℕ) : 0 ≤ Q.budget n := pathCost_nn _ _ _

theorem reference (L : ℕ) [NeZero L] :
    uniform Q.model.drive.path 0 = exactH L Q.model.ax Q.model.ay Q.model.mass :=
  Q.model.drive.zero

end Input

theorem homotopy_continuous (Q : Input) (x y m : ℝ) (B : Triple) (L : ℕ) [NeZero L] :
    Continuous (homotopy Q x y m B L) := by
  unfold homotopy rampH rampCell
  fun_prop

namespace Range
variable (h : Range Q q)
include h

theorem road_eq (L : ℕ) [NeZero L] (i : unitInterval) :
    Q.road L i = Q.path (fun _ => (i:ℝ)) := h.all_ramps _

theorem start (L : ℕ) [NeZero L] :
    Q.road L 0 = Q.unit • exactH L Q.model.ax Q.model.ay Q.model.mass := by
  rw [h.road_eq]
  exact congrArg (Q.unit • ·) (Q.reference L)

theorem stop (L : ℕ) [NeZero L] :
    Q.road L 1 = Q.H L := (h.road_eq L 1).trans (h.end_eq L)

theorem norm_road (hL : 2 ≤ L) {i : unitInterval} (hD : Diagonalizes (Q.road L i) D) :
    Diagonalizes (uniform Q.model.drive.path i) D := by
  rw [h.road_eq] at hD
  have hs := uniform_slow L i.2
  exact scale_diag (Q.herm_path hL hs) ((Q.model.drive.regular hL).hermitian hs)
    rfl h.physical_pos hD

theorem road_follows (hL : 2 ≤ L)
    (hf : Follows (uniform Q.model.drive.path) A Q.budget) :
    Follows (Q.road L) A Q.budget :=
  ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,fun i _ _ hD hF =>
    hf.2.2.2.2 i _ _ (h.norm_road hL hD) (h.norm_road hL hF)⟩

end Range

theorem Chosen.transport (h : Chosen Q q c r τ) (hL : 2 ≤ L) (hd : Driven Q C τ L) :
    ∃ A, Follows (Q.road L) A Q.budget ∧
      ∀ D F, Diagonalizes (exactH L Q.model.ax Q.model.ay Q.model.mass) D →
        Diagonalizes (Q.H L) F → band F = dress (A 1) (band D) := by
  have hg : 0 < Q.gap := mul_pos (by norm_num) h.ref_pos
  obtain ⟨A,hA⟩ := along hL (Q.model.drive.regular hL) hg hd.1
  refine ⟨A,h.road_follows hL hA,?_⟩
  intro D F hD hF
  apply hA.2.2.2.2 1 D F
  · rw [Q.reference]; exact hD
  have hF' := h.norm_diag hL hF
  change Diagonalizes (put Q.model.drive.path (1 : Cell L → ℝ)) F
  rw [Drive.one]
  exact hF'

end WeakSpin
end Kitaev
