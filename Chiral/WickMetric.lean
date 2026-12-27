module

public import Chiral.WickInverse

/-!
# The two equivalent expressions for a mixed vacuum coefficient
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

def cross (A T : Op d) (L G : Axis → Op d) (a c : Axis) :=
  star (termZ A L G a) * metric T L * termZ A L G c -
  (2:ℂ)⁻¹ • (star (termZ A L G a) + termZ A L G c)

omit [Fintype d] [DecidableEq d] in
theorem three_arms (L : Axis → Op d) (hd : distinct a b c) :
    ∑ j, L j = L a + L b + L c := by
  have he := (by decide : ∀ i j k, distinct i j k →
    (Finset.univ : Finset Axis) = {i,j,k}) a b c hd
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hd
  rw [he,Finset.sum_insert (by simp [ha,hb]),Finset.sum_insert (by simp [hc]),
    Finset.sum_singleton,add_assoc]

variable (h : StarSystem P T A L G)

include h

theorem StarSystem.cross_star (a c : Axis) : star (cross A T L G a c) = cross A T L G c a := by
  simp only [cross,star_sub,star_smul,star_inv₀,star_ofNat,star_add,star_mul,star_star,
    metric,star_one,h.tstar,star_sum,h.links,mul_assoc]
  rw [add_comm (termZ _ _ _ _)]

theorem StarSystem.recoverY (a : Axis) :
    termY L G a = (2:ℂ)⁻¹ • ((T+(2:ℂ) • L a) * termZ A L G a - P) := by
  rw [h.solveZ,add_sub_cancel_left,inv_smul_smul₀ (by norm_num)]

theorem StarSystem.leftY (a : Axis) :
    star (termY L G a) = (2:ℂ)⁻¹ • (star (termZ A L G a) * (T+(2:ℂ) • L a) - P) := by
  rw [h.recoverY,star_smul,star_inv₀,star_ofNat,star_sub,star_mul,star_add,star_smul,
    star_ofNat,h.tstar,h.links,h.proj.isSelfAdjoint.star_eq]

theorem StarSystem.cross_eq (hd : distinct a b c) :
    star (termZ A L G a) * (1+L b) * termZ A L G c +
    star (termZ A L G a) * termY L G c +
    star (termY L G a) * termZ A L G c = cross A T L G a c := by
  have hu := congrArg star (h.Zsector a)
  rw [star_mul,h.proj.isSelfAdjoint.star_eq] at hu
  rw [h.leftY,h.recoverY,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,hu,h.Zsector,
    cross,metric,three_arms _ hd]
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,mul_assoc]
  module

end Wick
end Kitaev
