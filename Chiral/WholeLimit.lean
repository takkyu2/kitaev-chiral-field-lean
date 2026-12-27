module

public import Chiral.WholeGrid

/-!
# Common Wick limits for all signed labels and all twists
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective MeasureTheory
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}
open QuasiFree

structure Mesh where
  side : ℕ
  [nz : NeZero side]
  even : Even side
  gauge : Gauge side

attribute [instance] Mesh.nz

def net : Filter Mesh := comap Mesh.side atTop

theorem pair_limit (h : RegularSymbol V) :
    Tendsto (fun s : Mesh => onGrid s.gauge V) net (𝓝 (pairing V)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hs : Tendsto Mesh.side net atTop := tendsto_comap
  have hc : Tendsto (fun s : Mesh =>
      sampleAvg s.side (kernel V i j) (SpinLimit.twistPoint s.gauge)) net
      (𝓝 (∫ t, kernel V i j t ∂area)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs.eventually (avg_limit (kernel_cont h i j) (half_pos hε))] with s hh
    rw [dist_eq_norm]
    exact (hh _).trans_lt (half_lt_self hε)
  refine (tendsto_const_nhds.mul hc).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop (PlaneSpin.size i.1)),
    hs.eventually (eventually_gt_atTop (PlaneSpin.size j.1))] with s hi hj
  exact (signed_grid s.even hi hj).symm

theorem wick_limit_signed (h : RegularSymbol V) (l : List Label) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ g : Gauge L,
      ‖wick (onGrid g V) l - wick (pairing V) l‖ ≤ ε := by
  have hh := ((wick_continuous l).tendsto _).comp (pair_limit h)
  have hv := Metric.tendsto_nhds.mp hh ε he
  rw [net,eventually_comap] at hv
  filter_upwards [hv] with L hL
  intro inst hl g
  have hh' := hL (⟨L,hl,g⟩ : Mesh) rfl
  rw [dist_eq_norm] at hh'
  exact hh'.le

end BulkCAR
end Kitaev
