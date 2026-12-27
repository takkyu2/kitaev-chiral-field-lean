module

public import Chiral.MetricColumns

/-!
# Reading the integer energy and Gram forms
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

def model (R : Op d) (D : Ladder d) (x y : Col) :=
  gram R 1 (ket D x) (ket D y) + (gram R 1 (ket D x) (toe D y) +
    gram R 1 (aux D x) (auxToe D y)) / 2

theorem gr_vac_ket (hr : State R) (h : Frame T R P D) (hx : valid 0 x = true) :
    gram R 1 1 (ket D x) = (emptyKey x:ℝ)/(scale:ℝ) := by
  rw [ket,gram_real',gr_head hr h hx,div_eq_inv_mul]

theorem gr_sq_ket (hr : State R) (h : Frame T R P D) (hx : valid 0 x = true) :
    gram R 1 (ket D x) (ket D x) = (square x:ℝ)/(scale:ℝ)^2 := by
  rw [ket,gram_real,gram_real',gr_square hr h hx]
  have hp := scale_pos
  field_simp

theorem gr_toe (hr : State R) (h : Frame T R P D) (hx : valid 0 x = true)
    (hy : valid 0 y = true) (hs : strict y = true) :
    gram R 1 (ket D x) (toe D y) =
      (twice x (flow y):ℝ)/(2*(base:ℝ)*(scale:ℝ)^2) := by
  have hg := gr_twice hr h hx (good_flow hy hs)
  rw [ket,toe,evolve,drift,gram_real,gram_real',gram_real',← hg]
  have hp := scale_pos
  have hb := base_pos
  field_simp

theorem gr_aux (hr : State R) (h : Frame T R P D)
    (hx : ready x = true) (hy : ready y = true) :
    gram R 1 (aux D x) (auxToe D y) =
      (halfMetric x y:ℝ)/(2*(base:ℝ)^3*(scale:ℝ)^2) := by
  have hu := read_bounds (unpack_ready hx).2
  have hv := read_bounds (unpack_ready hy).2
  rw [aux,auxToe,gram_real,gram_real',gr_toe hr h hu.1 hv.1 hv.2.1,halfMetric]
  have hp := scale_pos
  have hb := base_pos
  field_simp

theorem denom_pos : 0 < (denom:ℝ) := by
  simp only [denom,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  have hp := scale_pos
  have hb := base_pos
  positivity

theorem raw_B (hr : State R) (h : Frame T R P D) (hx : ready x = true) :
    (denom:ℝ) * model R D x x = (rawMetric x:ℝ) := by
  have hu := read_bounds (unpack_ready hx).1
  rw [model,gr_sq_ket hr h hu.1,gr_toe hr h hu.1 hu.1 hu.2.1,gr_aux hr h hx hx]
  simp only [denom,rawMetric,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
  have hp := scale_pos
  have hb := base_pos
  field_simp
  ring

end Col

end Bath

end Defect
end Kitaev
