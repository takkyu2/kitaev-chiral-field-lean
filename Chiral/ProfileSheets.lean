module

public import Chiral.ProfileTransport
public import Chiral.RoadSheets

/-!
# A single occupied line for inhomogeneous spin paths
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

namespace Chosen
variable (h : Chosen Q q c r τ)
include h

theorem profile_sheets (hl : Even L)
    (hL : sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass ≤ L) (hs : Slow s) :
    Sheets (occupied Q.model.ax Q.model.ay Q.model.mass) (Q.profile s) := by
  have h₂ := size_ge hL
  refine ⟨fun j => ⟨h.profile_herm h₂ hs j,eigenbasis_exists (h.profile_herm h₂ hs j)⟩,?_⟩
  intro A d hf j
  have hu := (hf.2.2.1 j).1
  refine ⟨carried_legs hu,?_⟩
  intro G hG
  obtain ⟨D,hD⟩ := eigenbasis_exists (h.profile_herm h₂ hs 0)
  exact physical_triplet h.ref hl hL (h.profile_reference h₂ hs hD)
    hu (hf.2.2.2.2 j D G hD hG)

theorem profile_limit :
    ProfileLimit Q Q.model.ax Q.model.ay Q.model.mass Q.response := by
  intro u v a b ε hε
  have hv := regular_occupied h.ref.hx h.ref.hy h.ref.mass
  filter_upwards [eventually_ge_atTop (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass),
    string_limit hv u v a b hε] with L hL hlim
  intro inst hl s hs A d hf j G R hG hR
  exact hlim (A j) G R (((h.profile_sheets hl hL hs).2 A d hf j).2 G hG) hR

end Chosen

end WeakSpin
end Kitaev
