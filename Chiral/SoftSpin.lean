module

public import Chiral.TopCorner
public import Chiral.HardFixed

/-!
# Soft channel on the physical spin corner of a nonperiodic sector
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

def process (k : Gauge L) (p : Cell L) (P : Obs L) (G : Op (Pin L)) (X : Obs L) :=
  topLeft (slice (plus P) (dress (spinTurn G) (observe k p X)))

theorem process_eq (k : Gauge L) (p : Cell L) (P : Obs L) (G : Op (Pin L)) (X : Obs L) :
    process k p P G X = topLeft (filter (gamma leg) (Swap.grade (Space L)) (plus P) G (input k p X)) :=
  rfl

theorem process_sector (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hs : s < L/2) (hx : Local (p,false) s X) (G : Op (Pin L)) :
    compressAt k (process k p P G X) = process k p P G X := by
  rw [compressAt,process_eq]
  exact top_sector leg (atom_plus hp.proj (hp.rank_one hL hl hn)) (leg_sector _) (sector_herm _)
    (input_test hL hs hx k).sector _

theorem process_herm (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hx : star X = X) (p : Cell L) (G : Op (Pin L)) :
    star (process k p P G X) = process k p P G X := by
  have hh : star (observe k p X) = observe k p X := by
    rw [observe,lifted,← map_star,← map_star,compressAt,star_mul,star_mul,
      (sector_proj _).isSelfAdjoint.star_eq,hx,mul_assoc]
  rw [process,← top_star,← slice_star (atom_plus hp.proj (hp.rank_one hL hl hn)),Matter.dress_star,hh]

def centered (k : Gauge L) (p : Cell L) (P : Obs L) (G : Op (Pin L)) (X : Obs L) :=
  process k p P G X - mean P X • sector k

theorem centered_sector (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hs : s < L/2) (hx : Local (p,false) s X) (G : Op (Pin L)) :
    compressAt k (centered k p P G X) = centered k p P G X := by
  have he := process_sector hL hl hp hn hs hx G
  unfold compressAt at *
  rw [centered,mul_sub,sub_mul,he,Matrix.mul_smul,Matrix.smul_mul,
    (sector_proj k).isIdempotentElem.eq,(sector_proj k).isIdempotentElem.eq]

theorem centered_norm (hL : 2 ≤ L) (hl : Even L) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (p : Cell L) (G : Op (Pin L)) (X : Obs L) :
    ‖centered k p P G X‖ ≤ ‖filter (gamma leg) (Swap.grade (Space L)) (plus P) G (input k p X) -
      mean (plus P) (input k p X) • both (sector k)‖ := by
  rw [centered,process_eq,input_mean hp hn hL hl]
  apply le_trans _ (Soft.top_norm _)
  rw [map_sub,map_smul,top_both]

theorem spin_window (hL : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (ht : 0 < t)
    (hb : Nuclear B b) (he : ∀ i j, j ∈ pins p s → B i j = masker (hardAt k x y κ t) i j) :
    Window (gamma leg) (Swap.grade (Space L)) (both (sector k)) (plus P)
      (hardAt k x y κ t) (pins p s) b :=
  ⟨spin_fibre hL hl hx hy hk hp hn,hard_star (Chart.star_eval _ _) (star_one _),
    hard_symm _ transpose_one,vacuum_fixed hL hp ht,B,hb,he⟩

theorem spin_second (hL : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (ht : 0 < t)
    (hs : s < L/2) (hX : Local (p,false) s X)
    (hb : Nuclear B b) (he : ∀ i j, j ∈ pins p s → B i j = masker (hardAt k x y κ t) i j) :
    ‖centered k p P (hardAt k x y κ t) X‖ ≤ 64*b^2*‖X‖ :=
  (centered_norm hL hl hp hn _ _ _).trans (((spin_window hL hl hx hy hk hp hn ht hb he).second_order
    (input_test hL hs hX k)).trans (mul_le_mul_of_nonneg_left (input_norm _ _ _) (by positivity)))

end Soft
end Kitaev
