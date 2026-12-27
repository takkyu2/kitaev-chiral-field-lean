module

public import Chiral.ColumnResidual

/-!
# Uniform operator bounds for normalized columns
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

variable {ch : Bool → Chain}

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

variable {v u : ℤ}

theorem read_bounds (hb : bounds x v u = true) :
    valid 0 x = true ∧ strict x = true ∧
    (mass₁ x:ℝ) ≤ (v:ℝ) * (scale:ℝ) ∧ (work x:ℝ) ≤ (u:ℝ) * (scale:ℝ) := by
  simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact ⟨hb.1.1,hb.1.2,by exact_mod_cast hb.2.1,by exact_mod_cast hb.2.2⟩

variable [Nonempty d]

theorem ket_norm (h : Moving ch T R P D) (hb : bounds x v u = true) : ‖ket D x‖ ≤ (v:ℝ) := by
  have hh := read_bounds hb
  rw [ket,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr scale_pos.le),inv_mul_le_iff₀ scale_pos,
    mul_comm (scale:ℝ)]
  exact (column_norm h hh.1).trans hh.2.2.1

theorem ket_rate (h : Moving ch T R P D) (hb : bounds x v u = true) :
    ‖action T (ket D x)‖ ≤ 6 * (u:ℝ) := by
  have hh := read_bounds hb
  rw [ket,action_real,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr scale_pos.le),
    inv_mul_le_iff₀ scale_pos]
  exact (column_rate h hh.1).trans ((mul_le_mul_of_nonneg_left hh.2.2.2
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring))

theorem ket_evolve (h : Moving ch T R P D) (hb : bounds x v u = true) :
    ‖action T (ket D x) - (scale:ℝ)⁻¹ • drift ch D x‖ ≤ (u:ℝ) / 10^9 := by
  have hh := read_bounds hb
  rw [ket,action_real,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr scale_pos.le),
    inv_mul_le_iff₀ scale_pos]
  exact (evolve_bound h hh.1 hh.2.1).trans ((div_le_div_of_nonneg_right hh.2.2.2
    (by norm_num : (0:ℝ) ≤ 10^9)).trans_eq (by ring))

end Col

end Bath

end Defect
end Kitaev
