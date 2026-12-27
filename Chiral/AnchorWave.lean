module

public import Chiral.LocalPoincare

/-!
# Fourier normalization at arbitrary centers and signed displacements
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft PlaneSpin Effective
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {h : Gauge t.side} {u : t.side = L} {V : Effective.Symbol}

theorem root_signed (k : ZMod L) (n : ℤ) :
    Grid.root ((n:ZMod L) * k) = Grid.root k ^ n := by
  cases n with
  | ofNat n =>
    change Grid.root (((n:ℤ):ZMod L)*k) = Grid.root k ^ (n:ℤ)
    rw [Int.cast_natCast,zpow_natCast,Grid.root_pow]
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,Int.cast_neg,Int.cast_natCast,neg_mul,Grid.root_neg,_root_.zpow_neg,
      zpow_natCast,Grid.root_pow]
    apply eq_inv_of_mul_eq_one_right
    exact scalar_phase _ (Grid.norm_root _)

theorem wave_signed (k : Cell L) (p : Tile) :
    Grid.wave (PlaneSpin.delta L p) k = theta (Grid.root k.1) (Grid.root k.2) p := by
  simp only [Grid.wave,PlaneSpin.delta,theta,root_signed]

theorem theta_mul (a b c d : ℂ) (r : Tile) :
    theta (a*c) (b*d) r = theta a b r * theta c d r := by
  simp only [theta,mul_zpow]
  ring

def anchor (g : Gauge L) (c k : Cell L) := gaugePhase g c * Grid.wave c k

theorem anchor_phase (g : Gauge L) (c k : Cell L) :
    anchor g c k * star (anchor g c k) = 1 := by
  apply scalar_phase
  rw [anchor,norm_mul,gauge_unit,Grid.wave_norm,one_mul]

theorem orbit_signed (hl : Even L) (hg : nflux g = 0) (c k : Cell L) (p : Tile) :
    thread g c p * orbital g (c+PlaneSpin.delta L p) k =
      anchor g c k * theta (eigenphase g false k.1) (eigenphase g true k.2) p / L := by
  have hn (b) : twist g b ≠ 0 := norm_ne_zero_iff.mp (by rw [Paths.twist_norm]; norm_num)
  have ha : gaugePhase g c ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_unit]; norm_num)
  have hb : gaugePhase g (c+PlaneSpin.delta L p) =
      thread g c p * (gaugePhase g c * theta (twist g false) (twist g true) p) :=
    (div_mul_cancel₀ _ (mul_ne_zero ha (mul_ne_zero (zpow_ne_zero _ (hn false))
      (zpow_ne_zero _ (hn true))))).symm
  rw [orbital,diagonal_mul,hb,Grid.basis,Matrix.of_apply,Grid.wave_add,wave_signed,
    eigenphase,eigenphase,theta_mul,anchor]
  linear_combination
    (gaugePhase g c * theta (twist g false) (twist g true) p * Grid.wave c k *
      theta (Grid.root k.1) (Grid.root k.2) p / (L:ℂ)) * (thread_sq hl hg c p)

end SpinLimit
end Kitaev
