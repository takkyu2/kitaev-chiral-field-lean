module

public import Chiral.PhysicalPort
public import Chiral.ColumnBound

/-!
# Total price error on a normalized trial column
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

theorem number_error {X Y : Op d} (h : ‖X‖ ≤ 1) (he : ‖X-Y‖ ≤ 1/10^9) :
    ‖star X * X - star Y * Y‖ ≤ 3/10^9 := by
  have hy : ‖Y‖ ≤ 2 := by
    have hh := norm_sub_le X (X-Y)
    rw [sub_sub_cancel] at hh
    linarith
  have hh : ‖star X * (X-Y)‖ ≤ 1/10^9 := mul_unit (by rwa [norm_star]) he
  have ht := mul_small (show ‖star (X-Y)‖ ≤ 1/10^9 by rwa [norm_star]) hy
  rw [show star X * X - star Y * Y = star X * (X-Y) + star (X-Y) * Y by
    rw [star_sub,mul_sub,sub_mul]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hh ht).trans (by norm_num))

variable [Nonempty d]

theorem edge_error (h : StarSystem P T A E G) (hl : EdgeClifford E)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) :
    ‖(2:ℝ) • E a - edge0 D‖ ≤ 12/10^9 := by
  rw [edge_exact h hl,edge0,sub_sub_sub_cancel_left,norm_sub_rev,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact (mul_le_mul_of_nonneg_left (number_error (edge_norm h hl _) hd)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

def priceAct (T B X : Op d) := action T X + ((2:ℝ) • B) * X

theorem pay_error (h : StarSystem P T A E G) (hl : EdgeClifford E) (hf : Frame T R P D)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) {v u : ℤ}
    (hb : bounds x v u = true) :
    ‖priceAct T (E a) (ket D x) - power D x‖ ≤ ((u:ℝ)+12*(v:ℝ))/10^9 := by
  have ht := mul_small (edge_error h hl hd) (ket_norm hf hb)
  rw [sub_mul] at ht
  exact (diff_add (ket_evolve hf hb) ht).trans_eq (by ring)

end Col

end Bath

end Defect
end Kitaev
