module

public import Chiral.SpokeAccurate
public import Chiral.SpokeIdentify
public import Chiral.SpokeClose
public import Chiral.PhysicalKet

/-!
# Passing from finite columns to the physical price and metric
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

theorem near_representatives {W V : Op d} {r : ℝ}
    (h : X*R = W*R) (h' : Y*R = V*R) (he : ‖W-V‖ ≤ r) : Close R X Y r :=
  ⟨W-V,he,by rw [sub_mul,sub_mul,h,h']⟩

theorem price_R (ht : T*R = 0) (E : Axis → Op d) (a : Axis) (X : Op d) :
    price T E a * X * R = priceAct T (E a) X * R := by
  rw [price,priceAct,add_mul,add_mul,add_mul,act_R ht,two_smul,two_smul,mul_assoc]

def weighted (T : Op d) (E : Axis → Op d) (X : Op d) :=
  X + action T X + (∑ b, E b) * X

theorem weighted_R (ht : T*R = 0) (E : Axis → Op d) (X : Op d) :
    metric T E * X * R = weighted T E X * R := by
  simp only [metric,weighted,add_mul,one_mul,act_R ht,mul_assoc]

variable [Nonempty d]

theorem Accurate.price_error (h : Accurate T R P A E a D) (hb : bounds x v u = true) :
    ‖priceAct T (E a) (ket D x) - price0 D x‖ ≤ ((u:ℝ) + 18*v) / 10^9 := by
  have he := mul_small h.bond (ket_norm h.frame hb)
  rw [sub_mul] at he
  have hh : ‖(2:ℝ) • (E a * ket D x) - (2:ℝ) • (bond0 D * ket D x)‖ ≤
      2 * (9/10^9 * (v:ℝ)) := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  rw [priceAct,Matrix.smul_mul]
  exact (diff_add (ket_evolve h.frame hb) hh).trans_eq (by ring)

theorem Accurate.metric_error (h : Accurate T R P A E a D) (hb : bounds x v u = true) :
    ‖weighted T E (ket D x) - metric0 D x‖ ≤ ((u:ℝ) + 27*v) / 10^9 := by
  have he := mul_small h.all (ket_norm h.frame hb)
  rw [sub_mul] at he
  exact (diff_add (diff_add (show ‖ket D x - ket D x‖ ≤ 0 by simp) (ket_evolve h.frame hb))
    he).trans_eq (by ring)

theorem Accurate.axis_mul (h : Accurate T R P A E a D) (hb : bounds x v u = true) :
    ‖(4:ℝ) • (A*ket D x) - (4:ℝ) • (axis0 D*ket D x)‖ ≤ 4*(1/10^9*(v:ℝ)) := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),← sub_mul]
  exact mul_le_mul_of_nonneg_left (mul_small h.center (ket_norm h.frame hb)) (by norm_num)

end Defect.Spokes
end Kitaev
