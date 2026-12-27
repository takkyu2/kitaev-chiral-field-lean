module

public import Chiral.ColumnBound

/-!
# Auxiliary columns used in the positive Gram metric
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

variable {T R P A : Op d} {D : Ladder d} {E G : Axis → Op d} {a : Axis}

def aux (D : Ladder d) (x : Col) := (base:ℝ)⁻¹ • ket D (both x)
def auxToe (D : Ladder d) (x : Col) := (base:ℝ)⁻¹ • toe D (both x)

def ready (x : Col) := bounds x 28 168 && bounds (both x) (32*base) (48*base)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem z_aux : bounds (both zTrial) (32*base) (48*base) = true := by decide +kernel

theorem z_ready : ready zTrial = true := by rw [ready,basic_checks.2.1,z_aux]; rfl
theorem vac_ready : ready vac = true := by decide +kernel

theorem unpack_ready (hx : ready x = true) :
    bounds x 28 168 = true ∧ bounds (both x) (32*base) (48*base) = true := by
  simpa only [ready,Bool.and_eq_true] using hx

theorem aux_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    aux D x * R = center D * ket D x * R := by
  rw [aux,ket,Matrix.smul_mul,Matrix.smul_mul,both_eq h hx,smul_comm (scale:ℝ)⁻¹,
    inv_smul_smul₀ base_pos.ne',ket,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]

variable [Nonempty d]

theorem aux_norm (h : Frame T R P D) (hx : ready x = true) : ‖aux D x‖ ≤ 32 := by
  rw [aux,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr base_pos.le),inv_mul_le_iff₀ base_pos]
  exact (ket_norm h (unpack_ready hx).2).trans_eq (by push_cast; ring)

theorem aux_rate (h : Frame T R P D) (hx : ready x = true) :
    ‖action T (aux D x)‖ ≤ 288 := by
  rw [aux,action_real,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr base_pos.le),
    inv_mul_le_iff₀ base_pos]
  exact (ket_rate h (unpack_ready hx).2).trans_eq (by push_cast; ring)

theorem aux_evolve (h : Frame T R P D) (hx : ready x = true) :
    ‖action T (aux D x) - auxToe D x‖ ≤ 48 / 10^9 := by
  rw [aux,action_real,auxToe,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr base_pos.le),
    inv_mul_le_iff₀ base_pos]
  exact (ket_evolve h (unpack_ready hx).2).trans_eq (by push_cast; ring)

theorem initial_norm (h : Frame T R P D) (hx : ready x = true) : ‖ket D x‖ ≤ 28 := by
  simpa only [Int.cast_ofNat] using ket_norm h (unpack_ready hx).1

theorem initial_rate (h : Frame T R P D) (hx : ready x = true) :
    ‖action T (ket D x)‖ ≤ 1008 :=
  (ket_rate h (unpack_ready hx).1).trans (by norm_num)

theorem initial_evolve (h : Frame T R P D) (hx : ready x = true) :
    ‖action T (ket D x) - toe D x‖ ≤ 168 / 10^9 :=
  (ket_evolve h (unpack_ready hx).1).trans (by norm_num)

end Col

end Bath

end Defect
end Kitaev
