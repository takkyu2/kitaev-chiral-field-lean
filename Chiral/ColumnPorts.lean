module

public import Chiral.ColumnCAR

/-!
# The two endpoint insertions on the column space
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

theorem unpack (a : ℤ) : (a:ℝ) = (base:ℝ) * scalar a := by
  rw [scalar,mul_div_cancel₀ _ base_pos.ne']

theorem lower_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (lower x) * R = (base:ℝ) • (port D * (realize D x * R)) := by
  rw [lower,realize_plus,realize_times,realize_times,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    destroy_at h (by decide) hx,create_at h,mul_assoc,port,add_mul,
    Matrix.smul_mul,Matrix.smul_mul,smul_add,smul_smul,smul_smul,← unpack,← unpack]

theorem upper_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (upper x) * R = (base:ℝ) • (star (port D) * (realize D x * R)) := by
  rw [upper,realize_plus,realize_times,realize_times,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    destroy_at h (by decide) hx,create_at h,mul_assoc,port,star_add,star_smul,star_smul,
    star_star,star_trivial (scalar plusChain.first),star_trivial (scalar minusChain.first),add_mul,Matrix.smul_mul,Matrix.smul_mul,smul_add,
    smul_smul,smul_smul,← unpack,← unpack]

theorem both_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (both x) * R = (base:ℝ) • (center D * (realize D x * R)) := by
  rw [both,realize_plus,add_mul,lower_eq h hx,upper_eq h hx,center,add_mul,smul_add]

theorem number_eq (h : Frame T R P D) (hx : valid 0 x = true) :
    realize D (upper (lower x)) * R =
      ((base:ℝ)^2) • (star (port D) * port D * (realize D x * R)) := by
  rw [upper_eq h (good_lower hx),lower_eq h hx,Matrix.mul_smul,smul_smul,sq,mul_assoc]

end Col

end Bath

end Defect
end Kitaev
