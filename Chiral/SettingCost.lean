module

public import Chiral.SettingPath
public import Chiral.FixedDelta

/-!
# Uniform quadratic and cubic bounds for the entire drive correction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

open Thermal
variable {M : Setting}

structure WeakField (M : Setting) (u : ℝ) : Prop where
  hx : Near M.x
  hy : Near M.y
  weak : Weak M.J M.h u
  bare : |M.κ| ≤ u^3
  small : 36*u ≤ 1

def massCap := 1+massFee
def shiftCap := fee₂+fee₃
def deductCap := 2*fee₂+(2*fee₃+massFee*6)
def correctCap := deductCap+6
def extraCap := correctCap+deductCap
def disturbCap := 2*shiftCap+massCap

theorem massCap_pos : 0 < massCap := by unfold massCap; linarith [massFee_nn]
theorem shiftCap_nn : 0 ≤ shiftCap := add_nonneg fee₂_nn fee₃_nn
theorem deductCap_nn : 0 ≤ deductCap := by
  have h2 := fee₂_nn
  have h3 := fee₃_nn
  have := massFee_nn
  unfold deductCap
  positivity
theorem correctCap_pos : 0 < correctCap := by unfold correctCap; linarith [deductCap_nn]
theorem extraCap_pos : 0 < extraCap := add_pos_of_pos_of_nonneg correctCap_pos deductCap_nn
theorem disturbCap_pos : 0 < disturbCap :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) shiftCap_nn) massCap_pos

namespace WeakField
variable (hM : WeakField M u)
include hM

theorem nn : 0 ≤ u := hM.weak.nn
theorem one : u ≤ 1 := by linarith [hM.small]
theorem cube_sq : u^3 ≤ u^2 := pow_le_pow_of_le_one hM.nn hM.one (by decide)
theorem mass_bound : |M.mass| ≤ massCap*u^3 := by
  rw [Setting.mass,massCap,add_mul,one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,mul_comm massFee]
  exact add_le_add hM.bare (mul_le_mul hM.weak.product (fieldMass_bound hM.hx hM.hy)
    (abs_nonneg _) (pow_nonneg hM.nn _))

theorem shifts : |M.ax-M.x| ≤ shiftCap*u^2 ∧ |M.ay-M.y| ≤ shiftCap*u^2 := by
  have h₂ := correct₂ hM.hx hM.hy hM.weak
  have h₃ := correct₃ hM.hx hM.hy hM.weak
  have hh := mul_le_mul_of_nonneg_left hM.cube_sq fee₃_nn
  simp only [Setting.ax,Setting.ay,add_assoc,add_sub_cancel_left,shiftCap,add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add h₂.1 (h₃.1.trans hh)),
    (abs_add_le _ _).trans (add_le_add h₂.2 (h₃.2.trans hh))⟩

theorem shift_bound : |M.ax-M.x|+|M.ay-M.y|+|M.mass| ≤ disturbCap*u^2 := by
  rw [disturbCap,add_mul,two_mul,add_mul]
  exact add_le_add (add_le_add hM.shifts.1 hM.shifts.2)
    (hM.mass_bound.trans (mul_le_mul_of_nonneg_left hM.cube_sq massCap_pos.le))

theorem quad_piece (p : Cell L) :
    Piece (p,false) 1 (M.quad p) (2*(fee₂*u^2)) :=
  counter_piece (correct₂ hM.hx hM.hy hM.weak) ⟨L,p,false⟩

theorem cube_piece (p : Cell L) :
    Piece (p,false) 1 (M.cube p) ((2*fee₃+massFee*6)*u^2) := by
  have he := counter_piece (correct₃ hM.hx hM.hy hM.weak) ⟨L,p,false⟩
  have hf := mass_piece hM.hx hM.hy ⟨L,p,false⟩
  apply (he.add (hf.scale (Coupled.product M.h))).mono
  rw [add_mul,mul_assoc 2 fee₃,mul_comm (massFee*6)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hM.cube_sq fee₃_nn) (by norm_num))
    (mul_le_mul_of_nonneg_right (hM.weak.product.trans hM.cube_sq) hf.nonneg)

theorem deduct_piece (hs : Slow s) (p : Cell L) :
    Piece (p,false) 1 (deduction M.x M.y M.J M.h s p) (deductCap*u^2) := by
  apply (((hM.quad_piece p).real (s p^2)).add ((hM.cube_piece p).real (s p^3))).mono
  rw [deductCap,add_mul (2*fee₂),mul_assoc 2 fee₂]
  exact add_le_add (mul_le_of_le_one_left (hM.quad_piece p).nonneg (time_power hs _ _))
    (mul_le_of_le_one_left (hM.cube_piece p).nonneg (time_power hs _ _))

theorem correct_piece (p : Cell L) :
    Piece (p,false) 1 (M.correction p) (correctCap*u^2) := by
  apply (((hM.quad_piece p).add (hM.cube_piece p)).add
    ((joined_piece ⟨L,p,false⟩).real M.κ)).mono
  rw [correctCap,add_mul deductCap,deductCap,add_mul (2*fee₂),mul_assoc 2 fee₂,mul_comm (6:ℝ) (u^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hM.bare.trans hM.cube_sq) (by norm_num))

theorem extra_piece (hs : Slow s) (p : Cell L) :
    Piece (p,false) 1 (M.extra s p) (extraCap*u^2) := by
  rw [extraCap,add_mul]
  exact (hM.correct_piece p).sub (hM.deduct_piece hs p)

end WeakField

end PlaneSpin
end Kitaev
