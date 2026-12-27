module

public import Chiral.NoSoft
public import Chiral.VacuumExchange

/-!
# A physical spin column below the gap after exact vacuum exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

theorem narrow_unmixed (hl : Even L) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (hs : soft (high k x y κ t) = 0)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hY : IsStarProjection Y)
    (hz : sector k * Y = Y) (p : Cell L) (l : ℕ) (X : Obs L) :
    ‖observe k p (X*X) * narrow k x y κ t p l Y P‖ ≤ ‖X‖*‖X*P‖ := by
  have hf : nflux k = 0 := (Classical.byContradiction
    (fun h => hn (hp.active h)) : nflux k = 0 ∧ ¬periodic k).1
  rw [narrow_vanish hs]
  have hu := occupation_polar (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (matrix_unit hl hf hx hy hk)
  have hv := switched_vacuum (legs L) (.inl (far p)) (sector_proj k) (leg_sector k) hu
    (hp.counts hn) hz
  have hb : ‖switchPair leg * couple Y P‖ ≤ 1 := by
    have hh := flow_unit (copies (legs L)).skew (Real.pi/2)
    exact (CStarRing.norm_coe_unitary_mul (star (⟨_,hh⟩ : unitary _))
      (couple Y P)).le.trans ((couple_norm hp.proj hn Y).le.trans (proj_norm hY))
  apply (lift_column ((legs L).unit (.inl (far p))) hv hb (compressAt k (X*X))).trans
  rw [compressAt,mul_assoc _ (sector k),hp.support,mul_assoc,mul_assoc]
  exact (contract_left (proj_norm (sector_proj _)) _).trans (norm_mul_le _ _)

theorem narrow_hard (hl : Even L) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (ht : 0 < t) (he : 8*t ≤ bulkGap x y κ)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hY : IsStarProjection Y)
    (hz : sector k * Y = Y) (p : Cell L) (l : ℕ) (X : Obs L) :
    ‖observe k p (X*X) * narrow k x y κ t p l Y P‖ ≤ ‖X‖*‖X*P‖ := by
  have hf : nflux k = 0 := (Classical.byContradiction
    (fun h => hn (hp.active h)) : nflux k = 0 ∧ ¬periodic k).1
  exact narrow_unmixed hl hx hy hk (no_soft hl hf hx hy hk ht he) hp hn hY hz p l X

end Shell
end Kitaev
