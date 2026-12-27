module

public import Chiral.PhysicalTrial

/-!
# Control of the true spin kinetic energy on the reflected columns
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

theorem metric_half (h : StarSystem P T A E G) :
    metric T E = 1 + (2:ℝ)⁻¹ • (T + A*T*A) := by
  rw [h.defect,metric,two_smul]
  module

omit [DecidableEq d] in
theorem gr_scale (R B X Y : Op d) (c : ℝ) :
    gram R (c • B) X Y = c * gram R B X Y := by
  rw [Wick.gram,Wick.gram,Matrix.mul_smul,Matrix.smul_mul,← Complex.coe_smul,
    mean_smul,Complex.re_ofReal_mul]

theorem reflected (h : StarSystem P T A E G) (R X Y : Op d) :
    gram R (metric T E) X Y =
      gram R 1 X Y + (gram R T X Y + gram R T (A*X) (A*Y))/2 := by
  have he : gram R (A*T*A) X Y = gram R T (A*X) (A*Y) := by
    simp only [Wick.gram,star_mul,h.astar,mul_assoc]
  rw [metric_half h,gram_op_add,gr_scale,gram_op_add,he,div_eq_inv_mul]

theorem gr_action (ht : T * R = 0) (X Y : Op d) :
    gram R T X Y = gram R 1 X (action T Y) := by
  rw [gram_move]
  exact gr_right (by rw [act_R ht,mul_assoc]) _ _

theorem gr_norm {X Y : Op d} {u v : ℝ} (hr : State R) (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ v) :
    |gram R 1 X Y| ≤ u*v :=
  gram_abs hr zero_le_one (gram_unit_bound hr hx) (gram_unit_bound hr hy)
    ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy)

variable [Nonempty d]

theorem norm_center (h : StarSystem P T A E G) : ‖A‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary h.center.unit).le

theorem action_center (h : StarSystem P T A E G) (hl : EdgeClifford E) :
    ‖action T A‖ ≤ 6 := by
  have he : action T A = A * ((2:ℂ) • ∑ b, E b) := by
    rw [eq_sub_of_add_eq' h.defect.symm,mul_sub,← mul_assoc,← mul_assoc A A,
      h.center.sq,one_mul,action_eq]
  have hb (b : Axis) : ‖E b‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Reflection.unit ⟨h.links _,hl.1 _⟩)
  have hs : ‖∑ b, E b‖ ≤ 3 := by
    refine (norm_sum_le _ _).trans ?_
    simp [hb,Axis]
  rw [he]
  apply mul_unit (norm_center h)
  rw [two_smul]
  exact (norm_add_le _ _).trans ((add_le_add hs hs).trans (by norm_num))

theorem reflected_rate (h : StarSystem P T A E G) (hl : EdgeClifford E)
    {X : Op d} (hx : ‖X‖ ≤ 28) (ht : ‖action T X‖ ≤ 1008) :
    ‖action T (A*X)‖ ≤ 1176 := by
  rw [action_mul]
  exact (norm_add_le _ _).trans ((add_le_add (mul_small (action_center h hl) hx)
    (mul_unit (norm_center h) ht)).trans (by norm_num))

end Col

end Bath

end Defect
end Kitaev
