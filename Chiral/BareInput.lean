module

public import Chiral.FieldPatch
public import Chiral.DriveBand

/-!
# Bare spin input and normalization in the absorbed exchange units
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
variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {K B h : Triple} {i : Axis}
variable {a b c d e u v w x y r τ J κ : ℝ}

namespace Input
variable (Q : Input)

def j := Q.J / Q.energy
def k := Q.κ / Q.energy
def z := Q.k + cubic Q.axes * Coupled.product Q.field
def leadingMass := 4*|Q.z| * nodeFactor Q.axes
def M := Q.energy * Q.leadingMass

def shifted (i : Axis) := Q.axes i-Q.j
def den := Q.shifted 2
def model : Setting where
  x := ratio Q.shifted 0
  y := ratio Q.shifted 1
  J := Q.j/Q.den
  h := Coupled.normalize Q.den Q.field
  κ := Q.k/Q.den

def refGap := bulkGap Q.model.ax Q.model.ay Q.model.mass
def predicted := Q.den * Q.refGap

theorem shift_eq (i : Axis) : Q.shifted i = (Q.K i-Q.J)/Q.energy := by
  unfold shifted axes Coupled.normalize j
  ring

theorem den_eq : Q.den = Q.unit / Q.energy := Q.shift_eq 2

theorem bare_formula : Q.z = Q.κ/Q.energy+cubic Q.axes * Coupled.product Q.h / Q.energy^3 := by
  unfold z field k Coupled.product Coupled.normalize
  ring

theorem ref_formula (hd : 0 < Q.den) :
    Q.den * Q.model.mass = Q.k + cubic Q.shifted * Coupled.product Q.field := by
  change Q.den * (Q.k/Q.den + Coupled.product (Coupled.normalize Q.den Q.field) *
      fieldMass (ratio Q.shifted 0) (ratio Q.shifted 1)) =
    Q.k + fieldMass (ratio Q.shifted 0) (ratio Q.shifted 1) / Q.den^2 * Coupled.product Q.field
  unfold Coupled.product Coupled.normalize
  field_simp

variable {Q}

theorem unit_eq (h : 0 < Q.energy) : Q.unit = Q.energy * Q.den := by
  rw [den_eq,mul_div_cancel₀ _ h.ne']

theorem unit_pos (h : 0 < Q.energy) (hd : 0 < Q.den) : 0 < Q.unit := by
  rw [unit_eq h]
  exact mul_pos h hd

theorem physical (h : 0 < Q.energy) (hd : 0 < Q.den) (L : ℕ) [NeZero L] :
    Q.H L = Q.unit • Q.model.drive.target L := by
  have ht := unit_pos h hd
  have he (x : ℝ) : x/Q.energy/Q.den = x/Q.unit := by
    rw [unit_eq h]
    ring
  have hi (i : Axis) : ratio Q.shifted i = (Q.K i-Q.J)/Q.unit := by
    change Q.shifted i/Q.den = _
    rw [shift_eq,he]
  have hh : Coupled.normalize Q.den Q.field = Coupled.normalize Q.unit Q.h :=
    funext fun i => he (Q.h i)
  have hr := rescale (L := L) Q.K Q.J Q.h Q.κ ht
  rw [original] at hr
  change Q.H L = Q.unit • spinH (fullExchange (ratio Q.shifted 0) (ratio Q.shifted 1)
      (Q.J/Q.energy/Q.den)) (Q.J/Q.energy/Q.den) (Coupled.normalize Q.den Q.field) (Q.κ/Q.energy/Q.den) L
  rw [hi,hi,he,he,hh]
  exact hr

end Input

theorem mag_axis (h : Triple) (i : Axis) : |h i| ≤ magSize h := by
  unfold magSize
  fin_cases i <;> simp <;> linarith [abs_nonneg (h 0),abs_nonneg (h 1),abs_nonneg (h 2)]

theorem product_scale (c : ℝ) (h : Triple) :
    Coupled.product (c • h) = c^3 * Coupled.product h := by
  simp only [Coupled.product,Pi.smul_apply,smul_eq_mul]
  ring

end WeakSpin
end Kitaev
