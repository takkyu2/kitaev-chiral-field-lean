module

public import Chiral.WickPair

/-!
# Real external coordinates on the three neighbors of a star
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

def x : Axis → ℂ := ![1,0,-1]
def y : Axis → ℂ := ![0,1,-1]

def wedge (a b : Axis) := x a * y b - y a * x b

@[simp] theorem x_star (a : Axis) : star (x a) = x a := by fin_cases a <;> simp [x]
@[simp] theorem y_star (a : Axis) : star (y a) = y a := by fin_cases a <;> simp [y]
@[simp] theorem x_sum : ∑ a, x a = 0 := by simp [Fin.sum_univ_three,x]
@[simp] theorem y_sum : ∑ a, y a = 0 := by simp [Fin.sum_univ_three,y]

theorem colors (a : Axis) : x a = 0 ∨ y a = 0 ∨ x a = y a := by
  fin_cases a <;> simp [x,y]

theorem wedge_step (a : Axis) : wedge a (a+1) = 1 := by
  fin_cases a <;> norm_num [wedge,x,y,Fin.reduceAdd]

theorem signs (h : distinct a b c) :
    wedge a c = -wedge a b ∧ wedge b c = wedge a b ∧
    orientation a b * wedge a b = Complex.I := by
  have hg : (b = a+1 ∧ c = a+2) ∨ (b = a+2 ∧ c = a+1) := by
    exact (by decide : ∀ i j k, distinct i j k → (j=i+1 ∧ k=i+2) ∨ (j=i+2 ∧ k=i+1)) a b c h
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases a <;>
    norm_num [wedge,x,y,orientation,Fin.reduceAdd]

def Pair (X Y : Op d) : Prop :=
  (∀ A, Commute (X*Y+Y*X) A) ∧ (∀ A, Commute (Y*Y) A)

def Single (X Y A : Op d) (a : Axis) (V : Op d) : Prop :=
  evenD X A = x a • V ∧ evenD Y A = y a • V

omit [DecidableEq d] in
theorem Single.vanish (h : Single X Y A a V) (hc : Pair X Y) : pairD X Y A = 0 := by
  rcases colors a with hx|hy|he
  · rw [pairD,h.1,hx,zero_smul,oddD,zero_mul,mul_zero,add_zero,smul_zero]
  · rw [pair_swap (hc.1 A),pairD,h.2,hy,zero_smul,oddD,zero_mul,mul_zero,add_zero,
      smul_zero,neg_zero]
  rw [pairD,h.1,he,← h.2]
  exact pair_repeat (hc.2 A)

omit [DecidableEq d] in
theorem Single.star (h : Single X Y A a V) (hx : star X = X) (hy : star Y = Y) :
    Single X Y (star A) a (-star V) := by
  constructor
  · rw [even_star hx,h.1,star_smul,x_star,smul_neg]
  rw [even_star hy,h.2,star_smul,y_star,smul_neg]

omit [DecidableEq d] in
theorem Single.mul (h : Single X Y A a V) (k : Single X Y B b W) (hc : Pair X Y) :
    pairD X Y (A*B) = (-wedge a b) • (V*W) := by
  rw [pair_mul,h.vanish hc,k.vanish hc,h.1,h.2,k.1,k.2]
  simp only [zero_mul,mul_zero,add_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  unfold wedge
  module

omit [DecidableEq d] in
theorem Single.triple (h : Single X Y A a V) (k : Single X Y B b W)
    (l : Single X Y C c Z) (hc : Pair X Y) :
    pairD X Y (A*B*C) =
      (-wedge a b) • (V*W*C) + (-wedge a c) • (V*B*Z) + (-wedge b c) • (A*W*Z) := by
  rw [pair_mul,h.mul k hc,l.vanish hc,even_mul,even_mul,h.1,h.2,k.1,k.2,l.1,l.2]
  simp only [mul_zero,add_zero,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  unfold wedge
  module

end Wick
end Kitaev
