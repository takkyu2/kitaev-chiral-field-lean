module

public import Chiral.PlaneOrient
public import Chiral.DiskRows

/-!
# Uniformly small local Clifford weight at low energy, including the exact zero modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}

variable {x y κ τ d u ε : ℝ} {P Q X : Obs L}


theorem bands (hl : Even L) (hg : nflux g = 0)
    (c : Chart (matrix g x y κ)) (f : ℝ → ℝ) :
    c.eval (fun z => f |z|) = twice (dress (orbital g) (rd (fun i => f (bandHalf g x y κ i)))) := by
  have he : magnitude (matrix g x y κ) = twice (dress (orbital g) (rd (bandHalf g x y κ))) := by
    rw [← bundle_real]
    apply CFC.sqrt_unique
    · rw [matrix_star,matrix_bundle hl hg,← bundle_mul (orbital_unit _),← bundle_mul (orbital_unit _)]
      congr 1
      funext i
      rw [Matrix.smul_mul,one_mul,smul_smul,sheet,← sq,bandHalf,delta_sq,← sq,symbol_square]
      rfl
    exact bundle_pos _ (by intro; unfold bandHalf Bloch.delta; positivity)
  rw [← twice_dress,double_diag] at he ⊢
  rw [flat_eval c (twice_unit (orbital_unit _)) he]
  congr 2
  funext i
  cases i <;> rfl

set_option maxHeartbeats 600000 in
theorem central_cost (hl : Even L) (hg : nflux g = 0) (hx : Near x) (hy : Near y)
    (hu : 0 < u) (hv : u ≤ 1) (hL : 1 ≤ L*u) (i : Pin L) :
    let D := soft (Shell.high g x y κ u)
    2*atD (D*star D) i ≤ (amplitude u)^2 := by
  let c := chart (matrix_star g x y κ)
  have he := soft_disk c (matrix_skew _ _ _ _) (show 0 < 2*u by positivity) (u := u) (by linarith)
  have hh := atD_mono he.2 i
  rw [diskOp,bands hl hg c (disk u),flat_diagonal] at hh
  have hs := hh.trans (disk_density hx hy hu hv hL g κ)
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold amplitude
  nlinarith only [sq_nonneg u]

theorem row_price {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    [Nonempty d] {C : n → Op d} {D : Op n} (hc : Legs C)
    (i : n) (hu : 0 ≤ u) (hp : 2*atD (D * star D) i ≤ u^2) : ‖row C D i‖ ≤ u := by
  have hf := row_norm_sq hc D i
  have hf' := hf.trans_eq (congrArg ((2:ℝ)*·) (atD_norm (mul_star_self_nonneg D) i))
  exact le_of_sq_le_sq (hf'.trans hp) hu

theorem central_small (hl : Even L) (hg : nflux g = 0) (hx : Near x) (hy : Near y)
    (hu : 0 < u) (hv : u ≤ 1) (hL : 1 ≤ L*u) (i : Pin L) :
    ‖row (gamma leg) (soft (Shell.high g x y κ u)) i‖ ≤ amplitude u :=
  row_price (Soft.graded_legs (gamma_graded (legs L))) i (by unfold amplitude; positivity)
    (central_cost hl hg hx hy hu hv hL i)

end PlaneSpin
end Kitaev
