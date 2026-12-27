module

public import Chiral.Pairing
public import Chiral.CovVacuum

/-!
# All finite spin-string moments in a single physical vacuum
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

def moment (U R : Obs L) (l : List Spot) :=
  mean (plus R) (productOp U l)

def contractions (L : ℕ) [NeZero L] (t : Bool → ℂ) (V : Symbol) (i j : Spot) :=
  2 * bundle (waveBasis L t) (samples L t V) (locate L j) (locate L i)

theorem gaussian (hu : U ∈ unitary (Obs L)) (hr : IsStarProjection R) (hn : R.rank = 1)
    (hp : IsStarProjection (covariance U R)) (l : List Spot) :
    moment U R l = wick (fun i j => 2 * covariance U R (locate L j) (locate L i)) l := by
  have he := cov_complement hu (Swap.pure_state hr hn)
  have hq : Polar (1 - covariance U R) :=
    ⟨hp.one_sub,by rw [transpose_sub,transpose_one,he]⟩
  have ha := (Swap.empty_iff hq).mpr (Swap.plus_kill (count_vacuum hr hn hp))
  have hv := wick_eq (gamma_graded (carried_legs hu)) hq ha (Swap.plus_state hr hn) (locate L) l
  rw [← he] at hv
  exact hv

theorem sheet_wick (hp : Slice g x y κ P) (hn : P ≠ 0) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hu : U ∈ unitary (Obs L)) (l : List Spot) :
    moment U (dress U P) l = wick (contractions L (twist g) (occupied x y κ)) l := by
  have he := slice_symbol hp hn hL hl hx hy hk hu
  have hr := proj_dress hu hp.proj
  have hrank := (rank_dress hu hp.proj).trans (hp.rank_one hL hl hn)
  have hc : IsStarProjection (covariance U (dress U P)) := by
    rw [he]
    exact sample_proj hx hy hk (twist_norm g)
  rw [gaussian hu hr hrank hc,he]
  rfl

end Effective
end Kitaev
