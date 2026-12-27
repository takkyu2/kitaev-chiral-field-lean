module

public import Chiral.ColumnGram
public import Chiral.ColumnNorm

/-!
# Volume-independent error for the many-fermion kinetic action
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

def drift (ch : Bool → Chain) (D : Ladder d) (x : Col) := (base:ℝ)⁻¹ • realize D (motion ch x)

abbrev evolve (D : Ladder d) (x : Col) := drift chain D x

theorem evolve_br (h : Moving ch T R P D) (i : ℕ) (l r : Col) :
    drift ch D (br i l r) = drift ch D l +
      (transfer ch D i * realize D r + D i * drift ch D r) := by
  simp only [drift,motion,shift,realize_plus,realize_times,create_at h,
    transfer,scalar,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,div_eq_inv_mul]
  abel

theorem diff_add {X Y V W : Op d} {a b : ℝ} (hx : ‖X-Y‖ ≤ a) (hv : ‖V-W‖ ≤ b) :
    ‖(X+V)-(Y+W)‖ ≤ a+b := by
  rw [show X+V-(Y+W) = X-Y+(V-W) by abel]
  exact (norm_add_le _ _).trans (add_le_add hx hv)

theorem evolve_bound [Nonempty d] (h : Moving ch T R P D) (hx : valid n x = true)
    (hs : strict x = true) :
    ‖action T (realize D x) - drift ch D x‖ ≤ (work x:ℝ) / 10^9 := by
  induction x generalizing n with
  | v a => simp [drift,realize,motion,work,action_one]
  | br i l r il ir =>
    rw [good_br] at hx
    rw [strict_br] at hs
    rw [realize,map_add,action_mul,evolve_br h,work,Int.cast_add,Int.cast_add]
    have he := mul_small (h.approx _ hs.1) (column_norm h hx.2.2.2)
    have ht := mul_unit (h.norm _ hx.2.1) (ir hx.2.2.2 hs.2.2)
    rw [sub_mul] at he
    rw [mul_sub] at ht
    exact (diff_add (il hx.2.2.1 hs.2.1) (diff_add he ht)).trans_eq (by ring)

end Col

end Bath

end Defect
end Kitaev
