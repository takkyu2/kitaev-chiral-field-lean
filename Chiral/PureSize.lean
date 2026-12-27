module

public import Chiral.BareGap

/-!
# Pure field of arbitrary direction with simultaneous Heisenberg exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B : Triple} {i : Axis}
variable {a b c d e u v w x y z q r τ J κ : ℝ}
variable {Q : Input}
variable {C F : ℝ} {s : Cell L → ℝ}
open FinalStep
variable {η β t : ℝ} {v₀ : Triple}

structure Pure (Q : Input) (β C : ℝ) : Prop where
  pos : 0 < Q.energy
  near : Around Q.axes
  bare : Q.κ = 0
  amp : 0 < Q.amp
  tilt : β*Q.amp^3 ≤ |Coupled.product Q.field|
  exchange : |Q.J| ≤ C*Q.energy*Q.amp

def pureScale (C : ℝ) := C+1
def pureFloor (β C : ℝ) := β/(pureScale C)^3

theorem pureScale_pos (hC : 0 ≤ C) : 0 < pureScale C := add_pos_of_nonneg_of_pos hC zero_lt_one

theorem pureFloor_pos (hβ : 0 < β) (hC : 0 ≤ C) : 0 < pureFloor β C :=
  div_pos hβ (pow_pos (pureScale_pos hC) _)

theorem Around.one (h : Around K) : 1 ≤ cubic K := by
  have hh := mul_le_mul_of_nonneg_left h.cube.square.2 h.positive.le
  linarith only [hh,h.certified.1]

namespace Pure
variable (h : Pure Q β C)
include h

theorem bound (hC : 0 ≤ C) : Q.q ≤ pureScale C*Q.amp := by
  apply max_le
  · rw [div_le_iff₀ h.pos,pureScale,add_mul,one_mul,add_mul]
    have hh : Q.amp*Q.energy = magSize Q.h := div_mul_cancel₀ _ h.pos.ne'
    linarith only [h.exchange,hh]
  rw [h.bare,abs_zero,zero_div,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)]
  exact (mul_pos (pureScale_pos hC) h.amp).le

theorem z_formula : Q.z = cubic Q.axes*Coupled.product Q.field := by
  rw [Input.z,Input.k,h.bare,zero_div,zero_add]

theorem z_floor (hC : 0 ≤ C) :
    pureFloor β C*(pureScale C*Q.amp)^((3:ℝ)) ≤ |Q.z| := by
  have hs := pureScale_pos hC
  rw [h.z_formula,abs_mul,abs_of_pos h.near.positive,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp only [pureFloor,mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
  exact h.tilt.trans (le_mul_of_one_le_left (abs_nonneg _) h.near.one)

theorem sign_match : 0 < Q.z ↔ 0 < Coupled.product Q.h := by
  rw [Q.bare_formula,h.bare,zero_div,zero_add,div_pos_iff_of_pos_right (pow_pos h.pos _),
    mul_pos_iff_of_pos_left h.near.positive]

theorem nonzero (hβ : 0 < β) : Coupled.product Q.h ≠ 0 := by
  have hp := (mul_pos hβ (pow_pos h.amp 3)).trans_le h.tilt
  have he : Coupled.product Q.field = Coupled.product Q.h / Q.energy^3 := by
    unfold Input.field Coupled.product Coupled.normalize
    ring
  rw [he] at hp
  exact fun eq => by simp [eq] at hp

theorem mass_eq : Q.M = 4*nodeFactor Q.axes*cubic Q.axes * |Coupled.product Q.h| / Q.energy^2 := by
  rw [Input.M,Input.leadingMass,Q.bare_formula,h.bare,zero_div,zero_add,abs_div,abs_mul,
    abs_of_pos h.near.positive,abs_of_pos (pow_pos h.pos 3)]
  have := h.pos
  field_simp

end Pure

end WeakSpin
end Kitaev
