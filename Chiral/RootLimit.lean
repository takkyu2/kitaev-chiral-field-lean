module

public import Chiral.FixedSlice

/-!
# The common local state of the massive reference vacua
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft PlaneSpin Effective
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {h : Gauge t.side} {u : t.side = L} {V : Effective.Symbol}
open MeasureTheory QuasiFree
open Schedule

def sheetLimit (x y κ : ℝ) : Filter (Rooted x y κ) := comap Rooted.t large

def continuum (V : Effective.Symbol) (i j : Strip) :=
  2 * ∫ z, signedKernel V j i z ∂area

theorem entries_limit (hv : RegularSymbol V) :
    Tendsto (fun s : Rooted x y κ => gridEntry s.t.side V (twistPoint s.k))
      (sheetLimit x y κ) (𝓝 (continuum V)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.mul
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := avg_limit (signed_cont hv j i) (half_pos hε)
  filter_upwards [(h.comap View.side).comap (Rooted.t (x := x) (y := y) (κ := κ))] with s hs
  rw [dist_eq_norm]
  exact (hs (twistPoint s.k)).trans_lt (half_lt_self hε)

theorem fixed_limit (h : NearModel x y κ) (l : List Letter) :
    ∃ z : ℂ, Tendsto (fun s : Rooted x y κ => mean s.R (s.t.op l))
      (sheetLimit x y κ) (𝓝 z) := by
  by_cases hh : PlaneSpin.code l ∈ moves
  · obtain ⟨z,v,_,hv⟩ := to_links hh
    have ha := ((wick_continuous (taps v)).tendsto _).comp
      (entries_limit (x := x) (y := y) (κ := κ) (regular_occupied h.hx h.hy h.mass))
    refine ⟨z * ((-Complex.I)^v.length * wick (continuum (occupied x y κ)) (taps v)),
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ha)).congr' ?_⟩
    filter_upwards [hv.comap Rooted.t] with s hs
    rw [hs,mean_smul,s.exact_chain h]
    rfl
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(charged_word hh).comap Rooted.t] with s hs
  have hs' : flat s.t.side * s.R = s.R := by
    rw [← s.hp.support,← mul_assoc,flat_sector s.big s.flat]
  rw [← s.state.compress (flat_proj _).isSelfAdjoint hs',hs]
  simp [mean]

end SpinLimit
end Kitaev
