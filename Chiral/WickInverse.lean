module

public import Chiral.StarSystem

/-!
# Differentiating the true inverse in one flux block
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

omit [DecidableEq d] in
theorem inverse_rule (hx : Commute X P) (he : A * B = P) (he' : B * A = P)
    (hs : P * B = B) : evenD X B = -(B * evenD X A * B) := by
  have hp := congrArg (evenD X) hs
  rw [even_mul,even_zero hx,zero_mul,zero_add] at hp
  have ht := congrArg (fun V => B * evenD X V) he
  change B * evenD X (A*B) = B * evenD X P at ht
  rw [even_zero hx,even_mul,mul_add,← mul_assoc,← mul_assoc,he',hp,mul_zero] at ht
  exact eq_neg_of_add_eq_zero_right ht

structure Wave (X P T A : Op d) (L : Axis → Op d) (f : Axis → ℂ) : Prop where
  herm : star X = X
  sector : Commute X P
  null : Commute X T
  arms : ∀ a, evenD X (L a) = f a • (Complex.I • A)
  sum : ∑ a, f a = 0

variable {f : Axis → ℂ}

omit [DecidableEq d] in
theorem Wave.static (h : Wave X P T A L f) : evenD X (∑ a, L a) = 0 := by
  have he : evenD X (∑ a, L a) = ∑ a, evenD X (L a) := by
    simp only [evenD,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
  rw [he]
  simp only [h.arms,← Finset.sum_smul,h.sum,zero_smul]

omit [DecidableEq d] in
theorem Wave.shiftedD (h : Wave X P T A L f) (a : Axis) :
    evenD X (shifted T L a) = -((2:ℂ) • (f a • (Complex.I • A))) := by
  rw [shifted,even_add,even_zero h.null,zero_add,even_scale,even_sub,h.static,h.arms,zero_sub,
    smul_neg]

theorem Wave.inverse (w : Wave X P T A L f) (h : StarSystem P T A L G) (a : Axis) :
    evenD X (G a) = (2:ℂ) • (f a • (Complex.I • (G a * A * G a))) := by
  rw [inverse_rule w.sector (h.solve a) (h.solve_rev a) (h.support a),w.shiftedD,mul_neg,
    neg_mul,neg_neg]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem Wave.end_rule (w : Wave X P T A L f) (h : StarSystem P T A L G) (a : Axis) :
    evenD X (termY L G a) = f a • (Complex.I • (A * termZ A L G a)) := by
  have ht : A * termZ A L G a =
      G a * A + (2:ℂ) • (G a * A * G a * (1+L a)) := by
    rw [termZ,termR,← mul_assoc,← mul_assoc,← mul_assoc,h.center.sq,one_mul,mul_add,
      mul_one,Matrix.mul_smul,termY,← mul_assoc (G a * A)]
  rw [ht,termY,even_mul,w.inverse h,even_add,even_one,zero_add,w.arms]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_add]
  module

theorem left_rule (h : StarSystem P T A L G) (wx : Wave X P T A L x) (wy : Wave Y P T A L y)
    (a : Axis) : Single X Y (star (termY L G a)) a (Complex.I • (star (termZ A L G a)*A)) := by
  have ht : Single X Y (termY L G a) a (Complex.I • (A * termZ A L G a)) :=
    ⟨wx.end_rule h a,wy.end_rule h a⟩
  simpa only [star_smul,star_mul,h.astar,Complex.star_def,Complex.conj_I,neg_smul,neg_neg]
    using ht.star wx.herm wy.herm

theorem mid_rule (wx : Wave X P T A L x) (wy : Wave Y P T A L y) (a : Axis) :
    Single X Y (1-L a) a (-(Complex.I • A)) := by
  constructor
  · rw [even_sub,even_one,wx.arms,zero_sub,smul_neg]
  rw [even_sub,even_one,wy.arms,zero_sub,smul_neg]

end Wick
end Kitaev
