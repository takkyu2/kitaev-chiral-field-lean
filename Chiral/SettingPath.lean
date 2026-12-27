module

public import Chiral.Setting

/-!
# Exact identity for the full microscopic drive at every cell time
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

namespace Setting
variable (M)

theorem pair_eq (p : Cell L) (t : ℝ) : M.drive.pairTerm p t = -M.quad p := by
  change Propagation.center ![-corrX M.x M.y M.two,-corrY M.x M.y M.two,0] 0 0 0 p = _
  rw [M.quad_eq,kinetic_link,kinetic_link,Propagation.center]
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,add_zero,sub_zero]
  rw [Fin.sum_univ_three]
  simp [Complex.coe_smul]

theorem cubic_eq (p : Cell L) (t : ℝ) : M.drive.cubic p t = -M.cube p := by
  simp only [Drive.cubic,Pi.add_apply,Pi.neg_apply,M.pair_eq]
  change Propagation.center (fullExchange M.x M.y M.J) M.J M.h M.κ p +
    -(kinetic M.ax M.ay M.mass p +
      (Propagation.center (fun _ => M.J) M.J M.h 0 p + -M.quad p)) = _
  rw [full_center,M.correction_eq,correction,kinetic_eq,kinetic_eq,zero_smul]
  abel

theorem path_cell (p : Cell L) (s : Cell L → ℝ) :
    M.drive.path p (s p) = kinetic M.x M.y 0 p + s p • Propagation.center (fun _ => M.J) M.J M.h 0 p
      + M.extra s p := by
  simp only [Drive.path,Pi.add_apply,timed,Complex.coe_smul,M.pair_eq,M.cubic_eq]
  change kinetic M.ax M.ay M.mass p + s p •
    (Propagation.center (fun _ => M.J) M.J M.h 0 p + s p • (-M.quad p + s p • -M.cube p)) = _
  rw [M.correction_eq,extra]
  change _ = _ + (M.correction p - (s p^2 • M.quad p + s p^3 • M.cube p))
  simp only [smul_add,smul_neg,smul_smul,pow_succ,pow_zero,one_mul,mul_assoc]
  abel

theorem path_sum (s : Cell L → ℝ) : put M.drive.path s =
    exactH L M.x M.y 0 + firstSum s M.J M.h + ∑ p, M.extra s p := by
  simp only [put,M.path_cell,Finset.sum_add_distrib,kinetic_sum,first_center]

theorem extra_sum (s : Cell L → ℝ) : exactH L M.x M.y 0 + ∑ p, M.extra s p =
    exactH L M.ax M.ay M.mass - ∑ p, deduction M.x M.y M.J M.h s p := by
  rw [M.correction_total]
  simp only [extra,Finset.sum_sub_distrib,add_sub_assoc]

end Setting

end PlaneSpin
end Kitaev
