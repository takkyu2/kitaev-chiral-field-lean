module

public import Chiral.Concentration
public import Chiral.Mode

/-!
# Uniform spectral weights in a small disk on any translated momentum grid
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Grid Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {k : Gauge L} {x y κ t u : ℝ} {m : ℕ}

theorem one_coordinate {z w : ℂ} (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hm : 0 < m) (hu : 0 ≤ u) (hmu : m*u ≤ 2) (hf : ‖f x y z w‖^2 ≤ 256*u^2) :
    (m:ℝ)^2 ≤ 1000000 * weight m x y z := by
  have he := weight_lower hx hy hz hw hm hf
  have hv : 1+(m:ℝ)^2*(25600*u^2) ≤ 125000 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hmu 2]
  have hh := weight_nonneg m x y z
  linarith only [he,mul_le_mul_of_nonneg_left hv hh]

theorem two_coordinates {z w : ℂ} (hx : Near x) (hy : Near y) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hm : 0 < m) (hu : 0 ≤ u) (hmu : m*u ≤ 2) (he : delta x y κ z w ≤ 8*u) :
    (m:ℝ)^4 ≤ 10^12 * (weight m x y z * weight m y x w) := by
  have hf : ‖f x y z w‖^2 ≤ 256*u^2 := by
    have hh := pow_le_pow_left₀ (delta_nn _ _ _ _ _) he 2
    rw [delta_sq] at hh
    nlinarith only [hh,sq_nonneg u,sq_nonneg (2*κ*S z w)]
  have ha := one_coordinate hx hy hz hw hm hu hmu hf
  have hb := one_coordinate hy hx hw hz hm hu hmu (by rwa [f_flip])
  exact (by ring : (m:ℝ)^4 = m^2*(m:ℝ)^2).trans_le
    ((mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)).trans_eq (by ring))

def disk (u s : ℝ) := if s ≤ 8*u then (1 : ℝ) else 0

theorem cone_weight (hx : Near x) (hy : Near y) (hu : 0 < u) (hm : 0 < m)
    (hmu : m*u ≤ 2) (hL : m ≤ L) (k : Gauge L) (κ : ℝ) :
    (m:ℝ)^4 * ∑ i, disk u (bandHalf k x y κ i) ≤ 10^12*(2*L*(m:ℝ))^2 := by
  have hh (i : Cell L) : (m:ℝ)^4 * disk u (bandHalf k x y κ i) ≤ 10^12 *
      (weight m x y (eigenphase k false i.1) * weight m y x (eigenphase k true i.2)) := by
    unfold disk
    split
    next he =>
      rw [mul_one]
      exact two_coordinates hx hy (eigenphase_unit _ _ _) (eigenphase_unit _ _ _) hm hu.le hmu he
    rw [mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _))
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sq]
  exact mul_le_mul (weight_sum hx hy hL (twist_norm k false)) (weight_sum hy hx hL (twist_norm k true))
    (Finset.sum_nonneg fun _ _ => weight_nonneg _ _ _ _) (by positivity)

end Shell
end Kitaev
