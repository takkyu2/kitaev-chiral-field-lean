module

public import Chiral.Copies

/-!
# Local embedding and the column estimate in terms of a single soft rotation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

def compressAt (k : Gauge L) (X : Obs L) := sector k * X * sector k

def observe (k : Gauge L) (p : Cell L) (X : Obs L) :=
  lifted ((legs L).unit (.inl (far p))) (compressAt k X)

theorem observe_bound (k : Gauge L) (p : Cell L) (X : Obs L) : ‖observe k p X‖ ≤ ‖X‖ :=
  (lift_norm _ _).trans (compress_norm (sector_proj k) X)

theorem observe_piece (hL : 2 ≤ L) (hs : s < L/2) (hx : Local (p,false) s X)
    (k : Gauge L) : Piece (copyC leg) (copyD leg) (pins p s) 0 (observe k p X) := by
  constructor
  · intro i hi
    have hu := outside hx k (far_corner hL hs (p,false)) i
      (lt_of_not_ge fun he => hi ((mem_pins i).mpr he))
    exact cross_zero.mpr ((exterior_extend (legs L) _ _ hu).map left)
  intro i
  exact cross_zero.mpr (tensor_comm (even_extend _ _) _)

theorem column_square (hp : IsStarProjection P) (hn : P ≠ 0) (hy : IsStarProjection Y)
    (hs : sector k * Y = Y) (hx : star X = X) (p : Cell L) :
    ‖X*Y‖^2 ≤ ‖observe k p (X*X) * couple Y P‖ := by
  rw [observe,lift_apply,couple_norm hp hn,sq,← CStarRing.norm_star_mul_self,star_mul,
    hy.isSelfAdjoint.star_eq,hx]
  have hh := congrArg star hs
  rw [star_mul,hy.isSelfAdjoint.star_eq,(sector_proj _).isSelfAdjoint.star_eq] at hh
  have hf := contract_left (proj_norm hy) (compressAt k (X*X) * Y)
  rw [compressAt,mul_assoc _ (sector k),hs,← mul_assoc Y,← mul_assoc Y,hh] at hf
  simpa only [compressAt,mul_assoc,hs] using hf

def output (Y P : Obs L) (B F : Op (Pin L)) (p : Cell L) (r : ℕ) :=
  rotated (copyC leg) (copyD leg) B F p r (couple Y P)

theorem move_column (hL : 2 ≤ L) (hs : s < L/2) (hx : Local (p,false) s X)
    (hh : star X = X) (hp : IsStarProjection P) (hn : P ≠ 0)
    (hy : IsStarProjection Y) (hz : sector k * Y = Y)
    (h : PolarTravel p r w a B) (q : PolarTravel p r w a F)
    (hv : soft F * soft B = soft B) (hl : s+8*m*w ≤ r)
    (hm : 60 ≤ m) (hk : n ≤ m)
    (hb : 0 ≤ b) (hc : Faint leg B p r Y b) (hd : EmptyRows leg B P) :
    ‖X*Y‖^2 ≤ ‖observe k p (X*X) * output Y P B F p r‖ +
      transferCost L p r s m n a b * ‖X‖^2 := by
  have hv' : ‖couple Y P‖ ≤ 1 := (couple_norm hp hn Y).le.trans (proj_norm hy)
  have he := after_exchange (copies (legs L)) h q hv hl hm hk
    (observe_piece hL hs (hx.mul hx) k) hv' (copy_faint hp hn hc) (copy_empty hd Y)
  apply (column_square hp hn hy hz hh p).trans (he.trans _)
  apply add_le_add le_rfl
  have := h.pos.nn
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((observe_bound _ _ _).trans (norm_mul_le _ _))
    (by unfold transferCost shellLoss; positivity)

end Shell
end Kitaev
