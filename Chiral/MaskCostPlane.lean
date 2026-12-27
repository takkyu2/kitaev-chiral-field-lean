module

public import Chiral.AllPockets
public import Chiral.MaskSupport
public import Chiral.SpinChannel

/-!
# Nuclear and nodal decompositions for the spin rotation on a ball
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

def firstCost (s : ℕ) (t : ℝ) := 4*mainCost s t
def restCost (s : ℕ) (t ε : ℝ) := 6*variation s t ε*firstCost s t

theorem mask_packed (hl : Even L) (hk : nflux k = 0) (hκ : κ ≠ 0)
    (hx : Near x) (hy : Near y) (hx₀ : Near x₀) (hy₀ : Near y₀)
    (he : |x₀-x|+|y₀-y| ≤ ε) (ht : 0 < t) (hu : t ≤ 1) (hL : 1 ≤ L*t)
    (hs : variation s t ε ≤ 1/2) (p : Cell L) :
    Packed (WaveTest k x₀ y₀ p s) (masker (hardAt k x y κ t) * pad p s)
      (firstCost s t) (restCost s t ε) := by
  let c := chart (matrix_star k x y κ)
  let U := twice (orbital k)
  have hh : U * atlas k x y κ t p s = diskOp c t * pad p s := by
    rw [diskOp,bands_eval hl hk hx hy hκ c (disk t),← twice_dress,atlas,dress,← mul_assoc,
      ← mul_assoc]
  have hv := (atlas_packed hx hy hx₀ hy₀ he ht hu hL hs k κ p).left
    (show ‖U‖ ≤ 1 from (unit_norm (twice_unit (orbital_unit _))).le)
  rw [hh] at hv
  have hq := hv.left (masker_bound (G := hardAt k x y κ t)
    (hard_star (Chart.star_eval _ _) (star_one _)))
  have hm : masker (hardAt k x y κ t) * diskOp c t = masker (hardAt k x y κ t) :=
    masker_disk c (matrix_skew _ _ _ _) ht
  rwa [← mul_assoc,hm] at hq

theorem restricted (A : Op (Pin L)) (i j : Pin L) (hj : j ∈ pins p s) :
    (A * pad p s) i j = A i j := by
  rw [pad,rd,mul_diagonal,near,ite_eq_left ((mem_pins j).mp hj),Complex.ofReal_one,mul_one]

theorem firstCost_nn (s : ℕ) (ht : 0 < t) : 0 ≤ firstCost s t := by
  unfold firstCost mainCost; positivity

theorem mask_nuclear (hl : Even L) (hk : nflux k = 0) (hκ : κ ≠ 0)
    (hx : Near x) (hy : Near y) (ht : 0 < t) (hu : t ≤ 1) (hL : 1 ≤ L*t)
    (hs : variation s t 0 ≤ 1/2) (p : Cell L) :
    Nuclear (masker (hardAt k x y κ t) * pad p s) (4*firstCost s t) := by
  have hh := (mask_packed hl hk hκ hx hy hx hy (by simp : |x-x|+|y-y| ≤ 0)
    ht hu hL hs p).full
  apply hh.raise
  unfold restCost
  linarith only [mul_le_mul_of_nonneg_right hs (firstCost_nn s ht)]

end Soft
end Kitaev
