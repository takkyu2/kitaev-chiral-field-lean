module

public import Chiral.WickMetric

/-!
# One oriented cubic path and its two-Majorana coefficient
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

def path (L G : Axis → Op d) (a b c : Axis) :=
  star (termY L G a) * (1-L b) * termY L G c

def response (L G : Axis → Op d) (a b c : Axis) :=
  (-orientation a b) • path L G a b c

def explicit (L : Axis → Op d) (a : Axis) := Complex.I • (L a * L (a+1))

omit [DecidableEq d] in
theorem i_pair (A B : Op d) :
    (Complex.I • A) * (Complex.I • B) = -(A * B) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]

variable (h : StarSystem P T A L G) (wx : Wave X P T A L x) (wy : Wave Y P T A L y)
  (hc : Pair X Y)
include h

theorem left_center (V : Op d) :
    (Complex.I • (V*A)) * (-(Complex.I • A)) = V := by
  rw [mul_neg,i_pair,neg_neg,mul_assoc,h.center.sq,mul_one]

theorem right_center (V W : Op d) :
    V * (-(Complex.I • A)) * (Complex.I • (A*W)) = V * W := by
  rw [mul_assoc,neg_mul,i_pair,neg_neg,← mul_assoc A A W,h.center.sq,one_mul]

theorem both_ends (b : Axis) (V W : Op d) :
    (Complex.I • (V*A)) * (1-L b) * (Complex.I • (A*W)) = -(V * (1+L b) * W) := by
  have he : A * (1-L b) * A = 1 + L b := by
    rw [mul_sub,mul_one,sub_mul,h.center.sq,h.flip,sub_neg_eq_add]
  rw [Matrix.smul_mul,i_pair,← he]
  simp only [mul_assoc]

include wx wy hc

theorem path_pair (hd : distinct a b c) :
    pairD X Y (path L G a b c) = (-wedge a b) • cross A T L G a c := by
  have ht : Single X Y (termY L G c) c (Complex.I • (A * termZ A L G c)) :=
    ⟨wx.end_rule h c,wy.end_rule h c⟩
  obtain ⟨hu,hv,_⟩ := signs hd
  rw [path,(left_rule h wx wy a).triple (mid_rule wx wy b) ht hc,hu,hv,
    left_center h,both_ends h,right_center h,← h.cross_eq hd]
  simp only [smul_add,neg_neg,smul_neg,neg_smul]
  abel

theorem response_pair (hd : distinct a b c) :
    pairD X Y (response L G a b c) = Complex.I • cross A T L G a c := by
  rw [response,pair_scale,path_pair h wx wy hc hd,smul_smul,neg_mul_neg,(signs hd).2.2]

theorem explicit_pair (a : Axis) : pairD X Y (explicit L a) = Complex.I • (1:Op d) := by
  have ht (j : Axis) : Single X Y (L j) j (Complex.I • A) := ⟨wx.arms _,wy.arms _⟩
  rw [explicit,pair_scale,(ht a).mul (ht _) hc,wedge_step,i_pair,h.center.sq,
    neg_one_smul,neg_neg]

end Wick
end Kitaev
