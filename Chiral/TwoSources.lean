module

public import Chiral.Price

/-!
# Two exact equations for the one-edge trial vectors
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

def injector (P A : Op d) (L : Axis → Op d) (a : Axis) :=
  (2:ℝ)⁻¹ • (P * A * (1+L a))
def termW (P A : Op d) (L G : Axis → Op d) (a : Axis) :=
  termR A G a * injector P A L a
def residualW (P T A : Op d) (L : Axis → Op d) (a : Axis) (w : Op d) :=
  injector P A L a - price T L a * w
def residualZ (P T A : Op d) (L : Axis → Op d) (a : Axis) (w z : Op d) :=
  P + (4:ℝ) • (A*w) - price T L a * z

variable (h : StarSystem P T A L G)
include h

theorem StarSystem.Rsector (a : Axis) : P * termR A G a = termR A G a := by
  rw [termR,← mul_assoc,← mul_assoc,h.charge.symm.eq,mul_assoc A P,h.support]

theorem StarSystem.Rprice (a : Axis) : termR A G a * price T L a = P := by
  have hx := congrArg star (h.solveR a)
  rwa [star_mul,termR,star_mul,star_mul,h.astar,h.herm,star_add,h.tstar,star_smul,star_ofNat,
    h.links,h.proj.isSelfAdjoint.star_eq,← mul_assoc A (G a) A] at hx

theorem StarSystem.Wsector (a : Axis) : P * termW P A L G a = termW P A L G a := by
  rw [termW,← mul_assoc,h.Rsector]

theorem StarSystem.solveW (a : Axis) :
    price T L a * termW P A L G a = injector P A L a := by
  rw [termW,price,← mul_assoc,h.solveR,injector,Matrix.mul_smul,← mul_assoc,← mul_assoc,
    h.proj.isIdempotentElem.eq]

theorem StarSystem.AW (a : Axis) : A * termW P A L G a = (2:ℝ)⁻¹ • termY L G a := by
  rw [termW,termR,injector,Matrix.mul_smul,Matrix.mul_smul,← mul_assoc,← mul_assoc,
    ← mul_assoc,← mul_assoc A (A * G a),← mul_assoc A A,h.center.sq,one_mul,mul_assoc (G a) A P,h.charge.eq,
    ← mul_assoc,h.support_rev,mul_assoc (G a) A,h.center.sq,mul_one,termY]

theorem StarSystem.ZW (a : Axis) :
    price T L a * termZ A L G a = P + (4:ℝ) • (A * termW P A L G a) := by
  rw [price,h.solveZ,h.AW,smul_smul,show (4:ℝ)*2⁻¹ = 2 by norm_num,two_smul,two_smul]

theorem StarSystem.pull_back (hw : P * W = W) (a : Axis) :
    termR A G a * (price T L a * W) = W := by rw [← mul_assoc,h.Rprice,hw]

theorem StarSystem.errorW (a : Axis) (hw : P * W = W) :
    termW P A L G a - W = termR A G a * residualW P T A L a W := by
  rw [residualW,mul_sub,h.pull_back hw,termW]

theorem StarSystem.errorZ (a : Axis) (W Z : Op d) :
    price T L a * (termZ A L G a - Z) =
      residualZ P T A L a W Z + (4:ℝ) • (A*(termW P A L G a - W)) := by
  rw [mul_sub,h.ZW,residualZ,mul_sub,smul_sub]; abel

end Wick
end Kitaev
