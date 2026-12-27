module

public import Chiral.ColumnFlow
public import Chiral.ColumnPorts
public import Chiral.ColumnCheck

/-!
# Denominators of the trial vectors and of the sparse kinetic action
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}


def ket (D : Ladder d) (x : Col) := (scale:ℝ)⁻¹ • realize D x
def toe (D : Ladder d) (x : Col) := (scale:ℝ)⁻¹ • evolve D x
def edge0 (D : Ladder d) := (2:ℝ) • (1:Op d) - (4:ℝ) • (star (port D) * port D)
def power (D : Ladder d) (x : Col) := toe D x + edge0 D * ket D x
def resX (D : Ladder d) (w : Col) := star (port D) - power D w
def resY (D : Ladder d) (w z : Col) := 1 + (4:ℝ) • (center D * ket D w) - power D z

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem total_eq : (total:ℝ) = (base:ℝ)^2 * (scale:ℝ) := by simp only [total,Int.cast_mul,Int.cast_pow]
theorem total_pos : 0 < (total:ℝ) := by rw [total_eq]; exact mul_pos (pow_pos base_pos 2) scale_pos

theorem scale_ket (D : Ladder d) (x : Col) : (scale:ℝ) • ket D x = realize D x :=
  smul_inv_smul₀ scale_pos.ne' _

theorem ket_vac (D : Ladder d) : ket D vac = 1 := by
  rw [ket,vac,realize,inv_smul_smul₀ scale_pos.ne']

theorem ket_comm {ch : Bool → Chain} (h : Moving ch T R P D) (x : Col) : Commute (ket D x) P :=
  (in_sector h x).smul_left _

theorem good_payment (hx : valid 0 x = true) (hs : strict x = true) :
    valid 0 (payment x) = true :=
  good_plus (good_times _ (good_flow hx hs)) (good_plus (good_times _ hx)
    (good_times _ (good_upper (good_lower hx))))

theorem pay_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (payment x) * R = (total:ℝ) • (power D x * R) := by
  have he : (base:ℝ)^2 • evolve D x = (base:ℝ) • realize D (flow x) := by
    rw [sq,mul_smul,evolve,drift,smul_inv_smul₀ base_pos.ne']
  have ht : (total:ℝ) • power D x = (base:ℝ)^2 • (evolve D x + edge0 D * realize D x) := by
    rw [total_eq,mul_smul,power,smul_add,← Matrix.mul_smul,scale_ket,
      toe,smul_inv_smul₀ scale_pos.ne']
  rw [← Matrix.smul_mul,ht]
  rw [payment,realize_plus,realize_plus,realize_times,realize_times,realize_times,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_ofNat,add_mul,add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,number_eq h hx,← Matrix.smul_mul,← he,
    edge0]
  simp only [add_mul,sub_mul,Matrix.smul_mul,mul_assoc,one_mul]
  module

end Col

end Bath

end Defect
end Kitaev
