module

public import Chiral.WickWaves

/-!
# Local inverse equations and the positive form in the quadratic coefficient
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Frequency
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d] {A B C X Y V W Z P : Op d}

open Coupled
variable {a b c : Axis} {R T H : Op d} {L G : Axis → Op d}

def shifted (T : Op d) (L : Axis → Op d) (a : Axis) :=
  T + (2:ℂ) • ((∑ b, L b)-L a)

def termY (L G : Axis → Op d) (a : Axis) := G a * (1+L a)
def termR (A : Op d) (G : Axis → Op d) (a : Axis) := A * G a * A
def termZ (A : Op d) (L G : Axis → Op d) (a : Axis) :=
  termR A G a * (1+(2:ℂ) • termY L G a)
def metric (T : Op d) (L : Axis → Op d) := 1+T+∑ a, L a

/-- All inverses are confined to the common sector P. -/
structure StarSystem (P T A : Op d) (L G : Axis → Op d) : Prop where
  proj : IsStarProjection P
  pos : 0 ≤ T
  center : Reflection A
  charge : Commute A P
  links : ∀ a, star (L a) = L a
  sector : ∀ a, Commute (L a) P
  flip : ∀ a, A * L a * A = -L a
  defect : A * T * A = T + (2:ℂ) • ∑ a, L a
  herm : ∀ a, star (G a) = G a
  support : ∀ a, P * G a = G a
  solve : ∀ a, shifted T L a * G a = P

variable (h : StarSystem P T A L G)

include h

theorem StarSystem.tstar : star T = T := h.pos.posSemidef.isHermitian

theorem StarSystem.astar : star A = A := h.center.herm

theorem StarSystem.sstar (a : Axis) : star (shifted T L a) = shifted T L a := by
  simp only [shifted,star_add,h.tstar,star_smul,star_ofNat,star_sub,star_sum,h.links]

theorem StarSystem.solve_rev (a : Axis) : G a * shifted T L a = P := by
  have hh := congrArg star (h.solve a)
  rwa [star_mul,h.herm,h.sstar,h.proj.isSelfAdjoint.star_eq] at hh

theorem StarSystem.support_rev (a : Axis) : G a * P = G a := by
  have hh := congrArg star (h.support a)
  rwa [star_mul,h.herm,h.proj.isSelfAdjoint.star_eq] at hh

theorem StarSystem.sandwich (a : Axis) :
    A * shifted T L a * A = T + (2:ℂ) • L a := by
  have he : A * (∑ b, L b) * A = -(∑ b, L b) := by
    simp only [Finset.mul_sum,Finset.sum_mul,h.flip,Finset.sum_neg_distrib]
  rw [shifted,mul_add,add_mul,h.defect,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
    he,h.flip]
  module

theorem StarSystem.solveR (a : Axis) :
    (T + (2:ℂ) • L a) * termR A G a = P := by
  rw [← h.sandwich,termR,← mul_assoc,← mul_assoc,mul_assoc _ A A,h.center.sq,mul_one,
    mul_assoc A _ (G a),h.solve,h.charge.eq,mul_assoc,h.center.sq,mul_one]

theorem StarSystem.solveZ (a : Axis) :
    (T + (2:ℂ) • L a) * termZ A L G a = P + (2:ℂ) • termY L G a := by
  rw [termZ,← mul_assoc,h.solveR,mul_add,mul_one,Matrix.mul_smul,termY,← mul_assoc,
    h.support]

theorem StarSystem.Zsector (a : Axis) : P * termZ A L G a = termZ A L G a := by
  rw [termZ,termR,← mul_assoc,← mul_assoc,← mul_assoc,h.charge.symm.eq,mul_assoc A P,h.support]

theorem StarSystem.metric_lower : 1 ≤ metric T L := by
  have hh := (dress_mono A h.pos)
  rw [dress,dress,mul_zero,zero_mul,h.astar,h.defect,two_smul] at hh
  have hv := add_nonneg h.pos hh
  rw [show T+(T+((∑ b, L b)+(∑ b, L b))) = (T+∑ b, L b)+(T+∑ b, L b) by abel] at hv
  rw [metric,add_assoc]
  rw [← two_smul ℝ] at hv
  have ht := smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) hv
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact le_add_of_nonneg_right ht

end Wick
end Kitaev
