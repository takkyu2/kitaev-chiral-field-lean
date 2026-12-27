module

public import Chiral.SpinChannel
public import Chiral.Under
public import Chiral.SpinZero

/-!
# Simultaneous stationarity over the entire closed low energy interval
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

variable {d : Chart (exactH L x y κ)}

def lowPart (d : Chart (exactH L x y κ)) (u : ℝ) (g : Gauge L) := sector g * under d u

theorem part_comm (hL : 2 ≤ L) (d : Chart (exactH L x y κ)) (u : ℝ) (g : Gauge L) :
    Commute (sector g) (under d u) :=
  (under_comm d u (Frequency.spin_sector hL g _ _ _)).symm

theorem part_proj (hL : 2 ≤ L) (d : Chart (exactH L x y κ)) (u : ℝ) (g : Gauge L) :
    IsStarProjection (lowPart d u g) := (sector_proj _).mul (under_proj _ _) (part_comm hL _ _ _)

theorem part_in (d : Chart (exactH L x y κ)) (u : ℝ) (g : Gauge L) :
    sector g * lowPart d u g = lowPart d u g := by
  rw [lowPart,← mul_assoc,(sector_proj _).isIdempotentElem.eq]

theorem sector_rows (hL : 2 ≤ L) (ht : 0 < t) (hu : u ≤ loopEnergy g x y κ + 4*t)
    (d : Chart (exactH L x y κ)) :
    EmptyRows leg (Shell.high g x y κ t) (lowPart d u g) := by
  intro i
  rw [lowPart,← mul_assoc]
  apply under_kill
  intro v z hz hv
  rw [← mulVec_mulVec]
  apply low_rows (legs L) (matrix_star g x y κ) (matrix_skew _ _ _ _)
    (chart (matrix_star _ _ _ _)) (by positivity : 0 < 2*t) i _ z
    (hz.trans (hu.trans_eq (by unfold loopEnergy; ring)))
  rw [mulVec_mulVec,form_exact hL,(Frequency.spin_sector hL g x y κ).eq,← mulVec_mulVec,
    hv,Matrix.mulVec_smul]

theorem interval_fixed (hL : 2 ≤ L) (hp : Slice k x y κ P) (ht : 0 < t)
    (hu : u ≤ loopEnergy k x y κ + 4*t) (d : Chart (exactH L x y κ)) :
    star (spinTurn (hardAt k x y κ t)) * couple (lowPart d u k) P = couple (lowPart d u k) P :=
  pair_fixed (legs L) (Chart.star_eval _ _) (sector_rows hL ht hu d) (slice_high hL hp ht)

theorem interval_exact (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (ht : 0 < t) (hu : u ≤ loopEnergy k x y κ + 4*t)
    (d : Chart (exactH L x y κ)) (p : Cell L) (X : Obs L) :
    lowPart d u k * (process k p P (hardAt k x y κ t) X - X) * lowPart d u k = 0 := by
  have he := spin_bound hL hl hp hn (G := hardAt k x y κ t)
    (hard_star (Chart.star_eval _ _) (star_one _)) (hard_symm _ transpose_one)
    (Swap.proj_norm (part_proj hL d u k)) (part_in _ _ _) (a := 0)
    (by rw [interval_fixed hL hp ht hu,sub_self,norm_zero]) p X
  rwa [(part_proj hL _ _ _).isSelfAdjoint.star_eq,mul_zero,zero_mul,norm_le_zero_iff] at he

end Soft
end Kitaev
