module

public import Chiral.PlaneRay

/-!
# Thermodynamic limit of the physical third-order response
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def RR (a : Axis) (p : Point) := termR (A p) (fun b => G b p) a
def YY (a : Axis) (p : Point) := termY (fun b => E b p) (fun b => G b p) a
def ZZ (a : Axis) (p : Point) := termZ (A p) (fun b => E b p) (fun b => G b p) a
def XX (a c : Axis) (p : Point) :=
  cross (A p) (T p) (fun b => E b p) (fun b => G b p) a c

theorem stable_RR (a : Axis) : Stable (RR a) := by
  have he : H a * RR a = P := funext fun p => (system p).solveR a
  have ht : RR a = rayOp a * P := by rw [← he,← mul_assoc,ray_left,one_mul]
  rw [ht]
  exact (stable_ray a).mul stable_P

theorem stable_G (a : Axis) : Stable (G a) := by
  have he : G a = A * RR a * A := by
    funext p
    rw [Pi.mul_apply,Pi.mul_apply,RR,termR,← mul_assoc,← mul_assoc,(system p).center.sq,
      one_mul,mul_assoc,(system p).center.sq,mul_one]
  rw [he]
  exact (stable_A.mul (stable_RR a)).mul stable_A

theorem stable_YY (a : Axis) : Stable (YY a) :=
  (stable_G a).mul (stable_one.add (stable_E a))

theorem stable_YYstar (a : Axis) : Stable (star (YY a)) := by
  have he : star (YY a) = (1+E a)*G a := by
    funext p
    change star (G a p * (1 + E a p)) = (1 + E a p) * G a p
    rw [star_mul,star_add,star_one,(system p).herm,(system p).links]
  rw [he]
  exact (stable_one.add (stable_E a)).mul (stable_G a)

theorem stable_ZZ (a : Axis) : Stable (ZZ a) :=
  (stable_RR a).mul (stable_one.add ((stable_YY a).scale 2))

theorem stable_ZZstar (a : Axis) : Stable (star (ZZ a)) := by
  have hr : star (RR a) = RR a := by
    funext p
    change star (A p * G a p * A p) = A p * G a p * A p
    rw [star_mul,star_mul,(system p).astar,(system p).herm,mul_assoc]
  have he : star (ZZ a) = (1 + (2:ℂ) • star (YY a)) * RR a := by
    change star (RR a * (1 + (2:ℂ) • YY a)) = _
    rw [star_mul,hr,star_add,star_one,star_smul,star_ofNat]
  rw [he]
  exact (stable_one.add ((stable_YYstar a).scale 2)).mul (stable_RR a)

theorem stable_XX {a b c : Axis} (hd : distinct a b c) : Stable (XX a c) := by
  have he : XX a c = star (ZZ a) * (1 + E b) * ZZ c +
      star (ZZ a) * YY c + star (YY a) * ZZ c :=
    funext fun p => ((system p).cross_eq hd).symm
  rw [he]
  exact ((((stable_ZZstar a).mul (stable_one.add (stable_E b))).mul (stable_ZZ c)).add
    ((stable_ZZstar a).mul (stable_YY c))).add ((stable_YYstar a).mul (stable_ZZ c))

def value (p : Point) := 2 * spinValue p.g p.Q p.f p.i

theorem value_limit : HasLimit value := by
  have h₀ := (stable_XX (a := 0) (b := 1) (c := 2) (by decide)).mean.realPart
  have h₁ := (stable_XX (a := 1) (b := 2) (c := 0) (by decide)).mean.realPart
  have h₂ := (stable_XX (a := 2) (b := 0) (c := 1) (by decide)).mean.realPart
  apply identical ((constant (2:ℝ)).mul (((h₀.add h₁).add h₂).mul (constant (3:ℝ)⁻¹)))
  filter_upwards with p
  rw [value,spinValue,coefficient,avgCross,div_eq_mul_inv]
  rfl

theorem plane_interval :
    ∃ z : ℝ, 488 ≤ z ∧ z ≤ 928 ∧ Tendsto value world (𝓝 z) := by
  obtain ⟨z,hz⟩ := value_limit
  have hb (p : Point) : 488 < value p ∧ value p < 928 :=
    spin_band p.large p.even p.flat p.period p.vac p.silent
  exact ⟨z,ge_of_tendsto hz (Eventually.of_forall fun p => (hb p).1.le),
    le_of_tendsto hz (Eventually.of_forall fun p => (hb p).2.le),hz⟩

end Plane

end Defect
end Kitaev
