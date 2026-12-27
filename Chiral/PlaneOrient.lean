module

public import Chiral.PlaneStalk

/-!
# An oriented Majorana frame compatible with every local bond
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana FluxBound Paths Wick Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {i j : Strip} {p q : Tile} {a b : Axis}
variable {t : View} {k : Gauge t.side} {z w : ℂ}


namespace View
variable (t : View) (k : Gauge t.side)

def signed (r : Tile) := if t.flip then -r else r
def pin (i : Strip) := Wick.point (t.site i)
def sign (i : Strip) := if t.flip && i.2 then (-1:ℂ) else 1
def align (i : Strip) := t.sign i*thread k t.center (t.signed i.1)
def odd (i : Strip) := t.align k i • leg (t.pin i)
def gammaAt (i : Strip) := t.align k i • gamma leg (t.pin i)

theorem point_eq (r : Tile) : t.point r = t.center + delta t.side (t.signed r) := by
  unfold point signed
  cases t.flip <;> simp [delta,sub_eq_add_neg]

theorem odd_eq (i : Strip) : t.odd k i = t.sign i •
    stalk k t.center (t.signed i.1) (xor t.flip i.2) := by
  simp only [odd,align,pin,site,point_eq,stalk,smul_smul]

theorem foot_eq (r : Tile) (a : Axis) : Coupled.foot (t.site (r,false)) a =
    t.center+delta t.side (if t.flip then -(r+shift a) else r) := by
  cases h : t.flip <;> simp [Coupled.foot,site,point_eq,signed,h]
  rw [← neg_add_rev,show delta t.side (-(r+shift a)) = delta t.side (-r)-offset t.side a by
    rw [← delta_shift,show -(r+shift a) = -r+ -shift a by abel,delta_add]
    simp [delta,sub_eq_add_neg]]
  abel

variable {k}

theorem align_real (hl : Even t.side) (hg : nflux k = 0) (i : Strip) :
    star (t.align k i) = t.align k i := by
  rw [align,star_mul',thread_real hl hg]
  unfold sign; split <;> simp

theorem align_sq (hl : Even t.side) (hg : nflux k = 0) (i : Strip) :
    t.align k i * t.align k i = 1 := by
  rw [align,mul_mul_mul_comm,thread_sq hl hg,mul_one]
  unfold sign; split <;> simp

theorem odd_bond (hl : Even t.side) (hg : nflux k = 0) (r : Tile) (a : Axis) :
    (-Complex.I) • (star (t.odd k (r,false))*t.odd k (r+shift a,true)) * sector k =
      arm (t.site (r,false)) a * sector k := by
  rw [← Coupled.arm_foot,t.foot_eq,← stalk_bond hl hg,t.odd_eq,t.odd_eq]
  cases h : t.flip
  · simp [signed,sign,h]
  simp only [signed,sign,h,Bool.and_false,Bool.and_true,ite_true,ite_false,Bool.false_eq_true,one_smul,
    neg_smul,Bool.xor_self,Bool.xor_false,mul_neg]
  rw [stalk_ba hl hg,neg_neg,show -(r+shift a)+shift a = -r by abel]

end View

end PlaneSpin
end Kitaev
