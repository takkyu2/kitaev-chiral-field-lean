module

public import Chiral.SpinFibre

/-!
# The exact two-vacuum identity for the hard exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

theorem mix_fixed (h : Pair C D) (hc : EmptyRows C B X) (hd : EmptyRows D B X) :
    mix C D (hard B 1) * X = 0 := by
  have he : mix C D (B*B) = (2:ℝ)⁻¹ • ∑ i, row C Bᵀ i * row D B i := by
    simpa only [transpose_transpose] using mix_rows C D Bᵀ B
  rw [hard,mul_one,mul_one,mix_add,he,mix_rows,add_mul,Matrix.smul_mul,
    Matrix.smul_mul,Finset.sum_mul,Finset.sum_mul]
  have hu (i : n) : row C B i * row D Bᵀ i * X = 0 := by
    rw [row_cross h,neg_mul,mul_assoc,hc i,mul_zero,neg_zero]
  simp only [hu]
  simp only [mul_assoc,show ∀ i, row D B i * X = 0 from hd,mul_zero,
    Finset.sum_const_zero,smul_zero,add_zero]

theorem flow_fixed [Nonempty d] (h : Pair C D) (hb : star B = B) (hc : EmptyRows C B X)
    (hd : EmptyRows D B X) : star (rotate C D (hard B 1)) * X = X := by
  have he := flow_small_star (mix_star h (hard_star hb (star_one _))
    (hard_symm B transpose_one)) (by positivity : 0 ≤ Real.pi/2) X
  rw [mix_fixed h hc hd,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  exact he

theorem pair_fixed [Nonempty d] (h : Legs C) (hb : star B = B) (hc : EmptyRows C B X) (hd : EmptyRows C B F) :
    star (rotate (copyC C) (copyD C) (hard B 1)) * couple X F = couple X F := by
  refine flow_fixed (copies h) hb (fun i => ?_) (copy_empty hd X)
  rw [copy_row,gamma_column,hc i,fromBlocks_zero,zero_kronecker]

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {k : Gauge L} {x y κ t r : ℝ} {P Y : Obs L}

def hardAt (k : Gauge L) (x y κ t : ℝ) := hard (Shell.high k x y κ t) 1
def spinTurn (G : Op (Pin L)) := rotate (copyC leg) (copyD leg) G

theorem vacuum_fixed (hL : 2 ≤ L) (hp : Slice k x y κ P) (ht : 0 < t) :
    star (spinTurn (hardAt k x y κ t)) * couple P P = couple P P :=
  pair_fixed (legs L) (Chart.star_eval _ _) (slice_high hL hp ht) (slice_high hL hp ht)

theorem energy_fixed (hL : 2 ≤ L) (hp : Slice k x y κ P) (ht : 0 < t)
    (hz : sector k * Y = Y) (hr : r ≤ loopEnergy k x y κ + 4*t)
    (hy : exactH L x y κ * Y = r • Y) :
    star (spinTurn (hardAt k x y κ t)) * couple Y P = couple Y P :=
  pair_fixed (legs L) (Chart.star_eval _ _) (empty_below hL ht hz hr hy) (slice_high hL hp ht)

end Soft
end Kitaev
