module

public import Chiral.FieldTransport
public import Chiral.BulkLine

/-!
# Exact fermionic observables throughout the physical spin path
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
open Effective
variable {σ : ℝ} {G : Frame (Space L)} {d : ℕ → ℝ} {j : unitInterval}

namespace Chosen
variable (h : Chosen Q q c r τ)
include h

theorem road_herm (hL : 2 ≤ L) (j : unitInterval) : (Q.road L j).IsHermitian := by
  rw [h.road_eq]
  exact Q.herm_path hL (uniform_slow L j.2)

theorem sheets (hl : Even L)
    (hL : sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass ≤ L) :
    Sheets (occupied Q.model.ax Q.model.ay Q.model.mass) (Q.road L) := by
  have hs := size_ge hL
  refine ⟨fun j => ⟨h.road_herm hs j,eigenbasis_exists (h.road_herm hs j)⟩,?_⟩
  intro A d hf j
  have hu := (hf.2.2.1 j).1
  refine ⟨carried_legs hu,?_⟩
  intro G hG
  obtain ⟨D,hD⟩ := eigenbasis_exists (h.road_herm hs 0)
  have he := h.norm_road hs hD
  rw [Q.reference] at he
  exact physical_triplet h.ref hl hL he hu (hf.2.2.2.2 j D G hD hG)

theorem bulk_limit : BulkLimit Q Q.model.ax Q.model.ay Q.model.mass Q.response := by
  intro u v a b ε hε
  have hv := regular_occupied h.ref.hx h.ref.hy h.ref.mass
  filter_upwards [eventually_ge_atTop (sizeCut (exchange Q.model.ax Q.model.ay) Q.model.mass),
    string_limit hv u v a b hε] with L hL hlim
  intro inst hl A d hf j G R hG hR
  exact hlim (A j) G R (((h.sheets hl hL).2 A d hf j).2 G hG) hR

end Chosen

end WeakSpin
end Kitaev
