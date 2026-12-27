module

public import Chiral.PureSize

/-!
# A uniform angular lower bound for any fixed direction off the three planes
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

theorem mag_pos (hv : Coupled.product v₀ ≠ 0) : 0 < magSize v₀ := by
  have hh : v₀ 0 ≠ 0 := fun he => hv (by rw [Coupled.product,he,zero_mul,zero_mul])
  exact (abs_pos.mpr hh).trans_le (mag_axis _ _)

theorem mag_scale (t : ℝ) (v : Triple) : magSize (t • v) = |t| * magSize v := by
  simp only [magSize,Pi.smul_apply,smul_eq_mul,abs_mul,mul_add]

def inclination (v : Triple) := |Coupled.product v| / magSize v ^ 3

theorem inclination_pos (hv : Coupled.product v₀ ≠ 0) : 0 < inclination v₀ :=
  div_pos (abs_pos.mpr hv) (pow_pos (mag_pos hv) _)

theorem product_div (t : ℝ) (v : Triple) :
    Coupled.product (Coupled.normalize t v) = Coupled.product v / t^3 := by
  unfold Coupled.product Coupled.normalize
  ring

theorem tilt_eq (hv : Coupled.product v₀ ≠ 0) (hk : 0 < Q.energy) (hh : Q.h = t • v₀) :
    inclination v₀ * Q.amp ^ 3 = |Coupled.product Q.field| := by
  rw [Input.amp,Input.field,hh,product_div,mag_scale,product_scale,abs_div,abs_mul,
    abs_pow,abs_of_pos (pow_pos hk 3),inclination]
  have := mag_pos hv
  field_simp

theorem Pure.of_direction (hk : 0 < Q.energy) (hx : Around Q.axes) (hk' : Q.κ = 0)
    (hv : Coupled.product v₀ ≠ 0) (ht : t ≠ 0) (hh : Q.h = t • v₀)
    (hj : |Q.J| ≤ C * Q.energy * Q.amp) : Pure Q (inclination v₀) C := by
  refine ⟨hk,hx,hk',?_,(tilt_eq hv hk hh).le,hj⟩
  rw [Input.amp,hh,mag_scale]
  exact div_pos (mul_pos (abs_pos.mpr ht) (mag_pos hv)) hk

def powerFactor (C τ : ℝ) := (zCap*(pureScale C)^3)^τ

theorem powerFactor_pos (hC : 0 ≤ C) (τ : ℝ) : 0 < powerFactor C τ :=
  Real.rpow_pos_of_pos (mul_pos zCap_pos (pow_pos (pureScale_pos hC) _)) _

theorem Pure.power (h : Pure Q β C) (hC : 0 ≤ C) (ht : 0 < τ)
    (hs : pureScale C*Q.amp ≤ 1/100) :
    |Q.z| ^ τ ≤ powerFactor C τ * Q.amp ^ (3*τ) := by
  have hh : Range Q (pureScale C*Q.amp) := ⟨h.pos,h.near,h.bound hC,hs⟩
  apply (Real.rpow_le_rpow (abs_nonneg _) hh.z_bound ht.le).trans_eq
  rw [mul_pow,← mul_assoc,Real.mul_rpow
    (mul_pos zCap_pos (pow_pos (pureScale_pos hC) _)).le (pow_nonneg h.amp.le _),
    ← Real.rpow_natCast Q.amp 3,← Real.rpow_mul h.amp.le]
  norm_num [powerFactor]

end WeakSpin
end Kitaev
