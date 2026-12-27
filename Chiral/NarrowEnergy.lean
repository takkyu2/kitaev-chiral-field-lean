module

public import Chiral.CoupleEnergy
public import Chiral.WindowEnergy
public import Chiral.HardColumn

/-!
# Volume-independent excitation energy moments for the transferred spin column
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

def copyEnergy (k : Gauge L) (x y κ : ℝ) :=
  raised (copyC leg) (matrix k x y κ) (loopEnergy k x y κ)

theorem narrow_sector (hz : sector k * Y = Y) (P : Obs L) (p : Cell L)
    (l : ℕ) (x y κ t : ℝ) :
    left (both (sector k)) * narrow k x y κ t p l Y P = narrow k x y κ t p l Y P :=
  couple_sector (legs L) (sector_herm _) (leg_sector _) hz _ _ _

theorem narrow_energy (h₂ : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (ht : 0 < t) (hv : t ≤ 1) (hL : 1 ≤ L*t)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hY : IsStarProjection Y)
    (p : Cell L) (l m : ℕ) :
    Moments (copyEnergy k x y κ) (narrow k x y κ t p l Y P) m (momentFactor m) (bandwidth l t) := by
  have hf : nflux k = 0 := (Classical.byContradiction
    (fun h => hn (hp.active h)) : nflux k = 0 ∧ ¬periodic k).1
  have he := coupled_vacuum (legs L) (slice_energy h₂ hp) Y
  have hr := (couple_norm hp.proj hn Y).le.trans (proj_norm hY)
  have hc := soft_rows hl hf hx hy hk ht hv hL ht (by linarith)
  have hd := soft_rows hl hf hx hy hk ht hv hL (show 0 < 2*t by positivity) le_rfl
  exact window_energy (copies (legs L)) (matrix_skew _ _ _ _) ht (Chart.star_eval _ _)
    (Chart.star_eval _ _) hc hd he hr p l m

end Shell
end Kitaev
