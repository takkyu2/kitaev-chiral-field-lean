module

public import Chiral.MetricAction
public import Chiral.MetricColumns

/-!
# Transport of the reflected kinetic form without a volume-dependent norm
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

variable [Nonempty d]
theorem center_action_error (h : StarSystem P T A E G) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9)
    (hx : ready x = true) : ‖A * ket D x - center D * ket D x‖ ≤ 56/10^9 := by
  rw [← sub_mul]
  exact (mul_small (center_diff h hd) (initial_norm hf hx)).trans (by norm_num)

theorem front_error (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T * R = 0)
    (hx : ready x = true) (hy : ready y = true) :
    |gram R T (A * ket D x) (A * ket D y) - gram R T (aux D x) (A * ket D y)| ≤
      (56 / 10^9) * 1176 := by
  have hv := aux_eq hf (read_bounds (unpack_ready hx).1).1
  rw [gr_left hr h.tstar hv,← gram_sub,gr_action ht]
  exact gr_norm hr (center_action_error h hf hd hx)
    (reflected_rate h hl (initial_norm hf hy) (initial_rate hf hy))

theorem back_error (h : StarSystem P T A E G) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T * R = 0)
    (hx : ready x = true) (hy : ready y = true) :
    |gram R T (aux D x) (A * ket D y) - gram R T (aux D x) (aux D y)| ≤
      (56 / 10^9) * 288 := by
  have hv := aux_eq hf (read_bounds (unpack_ready hy).1).1
  rw [gr_right hv,← gram_sub',gram_symm hr h.tstar,gr_action ht]
  exact gr_norm hr (center_action_error h hf hd hy) (aux_rate hf hx)

theorem reflected_error (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) (hr : State R) (ht : T * R = 0)
    (hx : ready x = true) (hy : ready y = true) :
    |gram R T (A * ket D x) (A * ket D y) - gram R 1 (aux D x) (auxToe D y)| ≤ 84/10^6 := by
  have h₁ := front_error h hl hf hd hr ht hx hy
  have h₂ := back_error h hf hd hr ht hx hy
  have h₃ : |gram R T (aux D x) (aux D y) - gram R 1 (aux D x) (auxToe D y)| ≤
      32 * (48 / 10^9) := by
    rw [gr_action ht,← gram_sub']
    exact gr_norm hr (aux_norm hf hx) (aux_evolve hf hy)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Col

end Bath

end Defect
end Kitaev
