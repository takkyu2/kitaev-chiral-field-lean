module

public import Chiral.ColumnNorm
public import Chiral.ColumnPorts

/-!
# Exact endpoint identities and operator-norm errors on a spin edge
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

theorem edge_adj (h : StarSystem P T A E G) (a : Axis) :
    star (edgeAnnihilator A (E a)) = (2:ℝ)⁻¹ • (A * (1+E a)) := by
  have ht := congrArg (· * A) (h.flip a)
  rw [mul_assoc _ A A,h.center.sq,mul_one,neg_mul] at ht
  rw [edgeAnnihilator,star_smul,star_trivial ((2:ℝ)⁻¹),star_sub,star_mul,h.links,h.astar,
    mul_add,mul_one,ht,sub_eq_add_neg]

theorem edge_sum (h : StarSystem P T A E G) (a : Axis) :
    edgeAnnihilator A (E a) + star (edgeAnnihilator A (E a)) = A := by
  rw [edge_adj h,edgeAnnihilator,mul_add,mul_one]
  module

theorem edge_inject (h : StarSystem P T A E G) (a : Axis) :
    injector P A E a = star (edgeAnnihilator A (E a)) * P := by
  rw [injector,edge_adj h,Matrix.smul_mul,h.charge.symm.eq,mul_assoc,mul_assoc,
    add_mul,one_mul,mul_add P,mul_one,(h.sector a).eq]

theorem edge_exact (h : StarSystem P T A E G) (hl : EdgeClifford E) (a : Axis) :
    (2:ℝ) • E a = (2:ℝ) • (1:Op d) -
      (4:ℝ) • (star (edgeAnnihilator A (E a)) * edgeAnnihilator A (E a)) := by
  rw [edgeAnnihilator,star_smul,star_trivial ((2:ℝ)⁻¹),star_sub,star_mul,h.links,h.astar,
    Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,mul_sub,← mul_assoc A A,h.center.sq,one_mul,
    ← mul_assoc _ A (E a),mul_assoc (E a) A A,h.center.sq,mul_one,hl.1]
  module

variable [Nonempty d]

theorem edge_norm (h : StarSystem P T A E G) (hl : EdgeClifford E) (a : Axis) :
    ‖edgeAnnihilator A (E a)‖ ≤ 1 := by
  have ha : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary h.center.unit
  have he : ‖E a‖ = 1 := CStarRing.norm_of_mem_unitary (Reflection.unit ⟨h.links _,hl.1 _⟩)
  rw [edgeAnnihilator,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith only [norm_sub_le A (A * E a),mul_unit ha.le he.le,ha]

omit [Nonempty d] in
theorem center_diff (h : StarSystem P T A E G)
    (hd : ‖edgeAnnihilator A (E a) - port D‖ ≤ 1/10^9) :
    ‖A - center D‖ ≤ 2/10^9 := by
  have he := norm_add_le (edgeAnnihilator A (E a) - port D)
    (star (edgeAnnihilator A (E a) - port D))
  rw [norm_star,star_sub,show ∀ X Y : Op d, X-Y+(star X-star Y) = (X+star X)-(Y+star Y)
    by intro X Y; abel,edge_sum h] at he
  unfold center
  linarith

end Col

end Bath

end Defect
end Kitaev
