module

public import Chiral.SpokeCost

/-!
# The physical representatives of all five integer actions
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

variable {E G : Axis → Op d} {a : Axis} {u v : ℤ}

variable [Nonempty d]

theorem Accurate.rw_close (h : Accurate T R P A E a D)
    (hs : StarSystem P T A E G) (ht : T*R = 0) (hp : P*R = R)
    (hw : bounds w 5 8 = true) :
    Close R (residualW P T A E a (trial D P w)) (shadow D (deltaW w)) (2/10^7) := by
  refine near_representatives (resW_R hs ht hp _ _ _) (shadow_w h.frame (read_bounds hw).1) ?_
  have hc : ‖star (edgeAnnihilator A (E a)) - initial D‖ ≤ 2/10^9 := by
    rw [edge_adj hs,mul_add,mul_one,initial,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    exact (mul_le_mul_of_nonneg_left (diff_add h.center h.tip)
      (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans (by norm_num)
  exact (diff_sub hc (h.price_error hw)).trans (by norm_num)

theorem Accurate.rz_close (h : Accurate T R P A E a D) (ht : T*R = 0) (hp : P*R = R)
    (hw : bounds w 5 8 = true) (hz : bounds z 30 39 = true) :
    Close R (residualZ P T A E a (trial D P w) (trial D P z))
      (shadow D (deltaZ w z)) (1/10^6) := by
  refine near_representatives (resZ_R ht hp _ _ _ _ _ _)
    (shadow_z h.frame (read_bounds hw).1 (read_bounds hz).1) ?_
  exact (diff_sub (diff_add (show ‖(1:Op d) - 1‖ ≤ 0 by simp) (h.axis_mul hw))
    (h.price_error hz)).trans (by norm_num)

theorem Accurate.metric_close (h : Accurate T R P A E a D) (ht : T*R = 0)
    (hy : bounds y 24 24 = true) :
    Close R (metric T E * ket D y) (shadow D (weightCol y)) (2/10^6) := by
  refine near_representatives (weighted_R ht E _) (shadow_read
    (ket_metric h.frame (read_bounds hy).1)) ?_
  exact (h.metric_error hy).trans (by norm_num)

theorem Accurate.j_close (h : Accurate T R P A E a D) (ht : T*R = 0)
    (hy : bounds (rotate 1 z) 24 24 = true) (hj : bounds j 430 600 = true) :
    Close R (firstDefect (metric T E * ket D (rotate 1 z)) (price T E a) (ket D j))
      (shadow D (deltaJ z j)) (2/10^5) := by
  let X := ket D (rotate 1 z)
  have he : firstDefect (metric T E * X) (price T E a) (ket D j)*R =
      ((2:ℝ) • weighted T E X - 1 - priceAct T (E a) (ket D j))*R := by
    simp only [firstDefect,sub_mul,Matrix.smul_mul,weighted_R ht,price_R ht]
  refine near_representatives he (shadow_j h.frame (read_bounds hy).1 (read_bounds hj).1) ?_
  have hm := mul_le_mul_of_nonneg_left (h.metric_error hy) (by norm_num : (0:ℝ) ≤ 2)
  rw [← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← norm_smul,smul_sub] at hm
  exact (diff_sub (diff_sub hm (show ‖(1:Op d) - 1‖ ≤ 0 by simp)) (h.price_error hj)).trans
    (by norm_num)

theorem Accurate.k_close (h : Accurate T R P A E a D) (ht : T*R = 0)
    (hj : bounds j 430 600 = true) (hk : bounds k 2100 3200 = true) :
    Close R (nextDefect A (price T E a) (ket D j) (ket D k))
      (shadow D (deltaK j k)) (1/10^4) := by
  have he : nextDefect A (price T E a) (ket D j) (ket D k)*R =
      ((4:ℝ) • (A*ket D j) - priceAct T (E a) (ket D k))*R := by
    rw [nextDefect,sub_mul,price_R ht,sub_mul]
  refine near_representatives he (shadow_k h.frame (read_bounds hj).1 (read_bounds hk).1) ?_
  exact (diff_sub (h.axis_mul hj) (h.price_error hk)).trans (by norm_num)

end Defect.Spokes
end Kitaev
