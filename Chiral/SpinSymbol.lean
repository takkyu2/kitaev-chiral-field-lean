module

public import Chiral.StringGrid
public import Chiral.StringCAR

/-!
# Exact finite momentum-space data from transported physical string expectations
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

theorem carried_legs (hu : U ∈ unitary (Obs L)) : Legs (carried U) where
  unit i := dress_unit hu ((string_legs L).unit i)
  skew i j hij := by
    simp only [carried,dress_star,← dress_mul hu,(string_legs L).skew i j hij]
    simp [dress]

theorem carried_mean (hu : U ∈ unitary (Obs L)) (P : Obs L) (i j : Pin L) :
    mean (dress U P) (star (carried U j) * carried U i) =
      mean P (star (stringLeg j) * stringLeg i) := by
  rw [carried,carried,dress_star,← dress_mul hu,mean,← dress_mul hu]
  exact unitary_trace hu _

theorem slice_symbol (hp : Slice g x y κ P) (hn : P ≠ 0) (hL : 2 ≤ L) (hl : Even L)
    (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hu : U ∈ unitary (Obs L)) :
    covariance U (dress U P) =
      bundle (waveBasis L (twist g)) (samples L (twist g) (occupied x y κ)) := by
  ext i j
  have he := slice_pair hp hn hL hl hx hy hk i j
  rw [occupied_on_grid hl (hp.present hn).1 hx hy hk] at he
  have hs : mean P (star (stringLeg j) * stringLeg i) =
      (signAt g (Patch.cell i) * signAt g (Patch.cell j)) * mean P (star (leg j) * leg i) := by
    rw [mean_comm,mean_comm P,mean,mean,← hp.support,← mul_assoc,sector_pair,Matrix.smul_mul,
      trace_smul,smul_eq_mul,mul_assoc _ (sector g) P]
  rw [covariance,Matrix.of_apply,carried_mean hu,hs,mul_left_comm,he,bare_bundle]
  rfl

end Effective
end Kitaev
