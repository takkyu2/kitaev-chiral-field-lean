module

public import Chiral.PlaneLegs

/-!
# The phase and energy factors away from the zero frequencies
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

def rho (k : Cell L) : ℝ := ‖amplitude k‖
def unitPhase (k : Cell L) := amplitude k / (rho k:ℂ)
def energy (k : Cell L) := 2*rho k

theorem energy_frac (k : Cell L) : energy k = 6*energyFrac k := by
  unfold energy rho energyFrac amplitude; ring

theorem rho_neg (k : Cell L) : rho (-k) = rho k := by simp [rho,amplitude_neg]
theorem unit_none {k : Cell L} (hk : amplitude k = 0) : unitPhase k = 0 := by
  simp [unitPhase,hk]
theorem unit_neg (k : Cell L) : unitPhase (-k) = star (unitPhase k) := by
  simp [unitPhase,rho_neg,amplitude_neg]
theorem unit_abs {k : Cell L} (hk : amplitude k ≠ 0) : ‖unitPhase k‖ = 1 := by
  simp [unitPhase,rho,hk]
theorem unit_cancel {k : Cell L} (hk : amplitude k ≠ 0) :
    star (unitPhase k) * unitPhase k = 1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_abs hk]
  norm_num

theorem rho_phase (k : Cell L) : (rho k:ℂ)*unitPhase k = amplitude k := by
  by_cases hk : amplitude k = 0
  · rw [unit_none hk,hk,mul_zero]
  have ht : (rho k:ℂ) ≠ 0 := by simp [rho,hk]
  rw [unitPhase,mul_div_cancel₀ _ ht]

theorem phase_product {k : Cell L} (hk : amplitude k ≠ 0) :
    unitPhase k * star (amplitude k) = (rho k:ℂ) := by
  rw [← rho_phase k,star_mul,show star (rho k:ℂ) = (rho k:ℂ) by simp,
    ← mul_assoc,mul_comm (unitPhase k),unit_cancel hk,one_mul]

theorem energy_pos {k : Cell L} (hk : amplitude k ≠ 0) : 0 < energy k :=
  mul_pos (by norm_num) (norm_pos_iff.mpr hk)

theorem energy_le (k : Cell L) : energy k ≤ 6 := by
  rw [energy_frac]; linarith only [(frac_mem k).2]

end Bath

end Defect
end Kitaev
