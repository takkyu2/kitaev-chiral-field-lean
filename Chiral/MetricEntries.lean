module

public import Chiral.MetricInteger

/-!
# Exact inequalities for the vacuum entry, overlap and quadratic form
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

def modelVac (R : Op d) (D : Ladder d) (y : Col) :=
  gram R 1 1 (ket D y) + gram R 1 (aux D vac) (auxToe D y) / 2

theorem raw_O (hr : State R) (h : Frame T R P D) (hx : ready x = true) :
    (denom:ℝ) * modelVac R D x = (rawOverlap x:ℝ) := by
  have hu := read_bounds (unpack_ready hx).1
  rw [modelVac,gr_vac_ket hr h hu.1,gr_aux hr h vac_ready hx]
  simp only [denom,rawOverlap,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
  have hp := scale_pos
  have hb := base_pos
  field_simp
  ring

theorem raw_D (hr : State R) (h : Frame T R P D) :
    (denom:ℝ) * modelVac R D vac = (rawD:ℝ) := by
  rw [raw_O hr h vac_ready]
  congr 1

theorem model_B (hr : State R) (h : Frame T R P D) : model R D zTrial zTrial ≤ 446 := by
  apply le_of_mul_le_mul_left _ denom_pos
  rw [raw_B hr h z_ready,mul_comm]
  exact_mod_cast checkB

theorem model_O (hr : State R) (h : Frame T R P D) : 29565/1000 ≤ modelVac R D zTrial := by
  have hh : 29565 * (denom:ℝ) ≤ 1000 * (rawOverlap zTrial:ℝ) := by exact_mod_cast checkO
  rw [← raw_O hr h z_ready] at hh
  apply le_of_mul_le_mul_left _ denom_pos
  linarith only [hh]

theorem model_D (hr : State R) (h : Frame T R P D) : modelVac R D vac ≤ 257470/100000 := by
  have hh : 100000 * (rawD:ℝ) ≤ 257470 * (denom:ℝ) := by exact_mod_cast checkD
  rw [← raw_D hr h] at hh
  apply le_of_mul_le_mul_left _ denom_pos
  linarith only [hh]

theorem head_bound (hr : State R) (h : Frame T R P D) : |gram R 1 1 (ket D zTrial)| ≤ 12 := by
  rw [gr_vac_ket hr h (read_bounds basic_checks.2.1).1,abs_div,abs_of_pos scale_pos,
    div_le_iff₀ scale_pos]
  exact_mod_cast basic_checks.2.2

end Col

end Bath

end Defect
end Kitaev
