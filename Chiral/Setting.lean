module

public import Chiral.DriveFirst
public import Chiral.AnchorTest

/-!
# The microscopic path with both exchange shifts and the odd mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

open Thermal

/-- Parameters in units of the absorbed z coupling. -/
structure Setting where
  x : ℝ
  y : ℝ
  J : ℝ
  h : Triple
  κ : ℝ

def link (a : Axis) (p : Cell L) := layout (exchangeTerm a) L p
def chiralCell (p : Cell L) := layout (join threeSum) L p

theorem kinetic_link (p : Cell L) (a : Axis) :
    link a p = -Kitaev.pair (bond L p a) a := by
  simp only [link,layout,exchangeTerm,sourceSite,View.origin]
  rfl

theorem chiral_eq (p : Cell L) :
    chiralCell p = -(∑ b : Bool, ∑ a, tripleSpin (p,b) a) := by
  have he (b : Bool) : threeSum ⟨L,p,b⟩ = -(∑ a, tripleSpin (p,b) a) := by
    simp only [threeSum,Finset.sum_apply,threeTerm,sourceSite,View.origin,Finset.sum_neg_distrib]
  change threeSum ⟨L,p,false⟩ + threeSum ⟨L,p,true⟩ = _
  rw [he,he,Fintype.sum_bool]
  abel

def kinetic (x y κ : ℝ) (p : Cell L) := Propagation.center (exchange x y) 0 0 κ p

theorem kinetic_eq (x y κ : ℝ) (p : Cell L) :
    kinetic x y κ p = x • link 0 p + y • link 1 p + link 2 p + κ • chiralCell p := by
  simp only [kinetic,Propagation.center,kinetic_link,chiral_eq,Pi.zero_apply,Complex.ofReal_zero,
    zero_smul,Finset.sum_const_zero,add_zero,sub_zero,Complex.coe_smul]
  rw [Fin.sum_univ_three]
  simp only [show exchange x y 0 = x from rfl,show exchange x y 1 = y from rfl,
    show exchange x y 2 = 1 from rfl,one_smul,smul_neg]
  abel

theorem kinetic_sum (x y κ : ℝ) :
    (∑ p : Cell L, kinetic x y κ p) = exactH L x y κ := by
  simp only [kinetic,exactH,Propagation.center,spinH,Kitaev.H,chirality,Site,
    Fintype.sum_prod_type,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Finset.smul_sum]

theorem full_center (x y J κ : ℝ) (h : Triple) (p : Cell L) :
    Propagation.center (fullExchange x y J) J h κ p =
      kinetic x y κ p + Propagation.center (fun _ => J) J h 0 p := by
  simp only [Propagation.center,kinetic,fullExchange,Complex.ofReal_add,add_smul,
    Finset.sum_add_distrib,Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
  abel

theorem counter_eq (x y : ℝ) (A : Family) (p : Cell L) :
    layout (counter x y A) L p = corrX x y A • link 0 p + corrY x y A • link 1 p := by
  simp only [layout,counter,tune,Pi.add_apply,Pi.smul_apply,Complex.coe_smul,
    corrX,corrY,link]

namespace Setting

variable (M : Setting)

def two := evenTwo M.x M.y M.J M.h
def three := evenThree M.x M.y M.J M.h
def ax := M.x + corrX M.x M.y M.two + corrX M.x M.y M.three
def ay := M.y + corrY M.x M.y M.two + corrY M.x M.y M.three
def mass := M.κ + Coupled.product M.h * fieldMass M.x M.y

def drive : Drive where
  K := fullExchange M.x M.y M.J
  J := M.J
  field := M.h
  κ := M.κ
  base := exchange M.ax M.ay
  mass := M.mass
  second := ![-corrX M.x M.y M.two,-corrY M.x M.y M.two,0]

def quad (p : Cell L) := layout (term₂ M.x M.y M.J M.h) L p
def cube (p : Cell L) := layout (term₃ M.x M.y M.J M.h) L p
def correction (p : Cell L) := M.quad p + M.cube p + M.κ • chiralCell p
def extra (s : Cell L → ℝ) (p : Cell L) :=
  M.correction p - deduction M.x M.y M.J M.h s p

theorem quad_eq (p : Cell L) :
    M.quad p = corrX M.x M.y M.two • link 0 p + corrY M.x M.y M.two • link 1 p :=
  counter_eq _ _ _ _

theorem cube_eq (p : Cell L) : M.cube p =
    (corrX M.x M.y M.three • link 0 p + corrY M.x M.y M.three • link 1 p) +
      (Coupled.product M.h * fieldMass M.x M.y) • chiralCell p := by
  rw [← counter_eq,← smul_smul]
  simp only [cube,term₃,layout,massTerm,Pi.add_apply,Pi.smul_apply,Complex.coe_smul,three,chiralCell]

theorem correction_eq (p : Cell L) :
    kinetic M.ax M.ay M.mass p = kinetic M.x M.y 0 p + M.correction p := by
  rw [kinetic_eq,kinetic_eq,correction,M.quad_eq,M.cube_eq,ax,ay,mass]
  simp only [add_smul,zero_smul]
  abel

theorem correction_total :
    exactH L M.ax M.ay M.mass = exactH L M.x M.y 0 + ∑ p, M.correction p := by
  rw [← kinetic_sum,← kinetic_sum]
  simp only [M.correction_eq,Finset.sum_add_distrib]

end Setting

end PlaneSpin
end Kitaev
