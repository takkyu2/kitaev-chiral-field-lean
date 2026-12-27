module

public import Chiral.StringWick

/-!
# Uniform thermodynamic limit of every Wick polynomial
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}
open QuasiFree
variable {t : Bool → ℂ} {V : Symbol}

structure Lattice where
  side : ℕ
  [nz : NeZero side]
  phase : Bool → ℂ
  unit : ∀ b, ‖phase b‖ = 1

attribute [instance] Lattice.nz

def bulk : Filter Lattice := comap Lattice.side atTop

theorem pairing_limit (h : RegularSymbol V) :
    Tendsto (fun s : Lattice => contractions s.side s.phase V) bulk (𝓝 (planePairs V)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.mul
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := symbol_limit h j.1 i.1 j.2 i.2 (half_pos hε)
  have hs : Tendsto Lattice.side bulk atTop := tendsto_comap
  filter_upwards [hs.eventually hc] with s hL
  rw [dist_eq_norm]
  exact (hL s.phase s.unit).trans_lt (half_lt_self hε)

theorem wick_limit (h : RegularSymbol V) (l : List Spot) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ t : Bool → ℂ, (∀ c, ‖t c‖ = 1) →
      ‖wick (contractions L t V) l - wick (planePairs V) l‖ ≤ ε := by
  have hh := ((wick_continuous (ι := Spot) l).tendsto _).comp (pairing_limit h)
  have hv := Metric.tendsto_nhds.mp hh ε he
  rw [bulk,eventually_comap] at hv
  filter_upwards [hv] with L hL
  intro inst t ht
  have hh' := hL (⟨L,t,ht⟩ : Lattice) rfl
  rw [dist_eq_norm] at hh'
  exact hh'.le

end Effective
end Kitaev
