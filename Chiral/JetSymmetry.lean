module

public import Chiral.CovMotion
public import Chiral.EchoJet

/-!
# Antisymmetry and imaginary character of the physical double derivative
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

theorem raw_skew (g : Gauge L) (p : Cell L) (X : Obs L) (i j : Pin L) :
    testJet g p i j X = -testJet g p j i X := by
  have hh := gamma_graded (legs L)
  have he : Commute (gamma leg j*gamma leg i + gamma leg i*gamma leg j) (Soft.input g p X) := by
    by_cases h : j = i
    · rw [h,(hh.gen _).sq]
      exact (Commute.one_left _).add_left (Commute.one_left _)
    rw [hh.skew j i h,neg_add_cancel]
    exact Commute.zero_left _
  simp only [testJet,Soft.grad_def,sign₂,one_ne_zero,ite_true,ite_false,neg_smul,one_smul,
    sub_neg_eq_add]
  have hf := he.eq
  rw [add_mul,mul_add,mul_assoc,mul_assoc (gamma leg i),← mul_assoc (Soft.input g p X),
    ← mul_assoc (Soft.input g p X)] at hf
  simp only [mul_sub,sub_mul,mul_assoc]
  simp only [mul_assoc] at hf
  rw [eq_neg_iff_add_eq_zero]
  linear_combination (norm := abel) hf

theorem raw_star (g : Gauge L) (p : Cell L) (hX : X.IsHermitian) (i j : Pin L) :
    star (testJet g p i j X) = -testJet g p i j X := by
  have he : star (Soft.input g p X) = Soft.input g p X := by
    rw [Soft.input,← map_star,compressAt,star_mul,star_mul,hX.star_eq,(sector_herm _).star_eq,
      mul_assoc]
  simp only [testJet,Soft.grad_def,sign₂,one_ne_zero,ite_true,ite_false,neg_smul,
    one_smul,sub_neg_eq_add,star_add,star_mul,gamma_star,star_sub,he]
  rw [← neg_sub (gamma leg i * Soft.input g p X),neg_mul,mul_neg]
  abel

namespace Sample
variable (s : Sample x y)

theorem jet_raw (i j : Strip) (X : Obs s.t.side) :
    s.jet i j X = (s.t.align s.k i * s.t.align s.k j) *
      mean (plus s.R) (testJet s.k s.t.center (s.t.pin i) (s.t.pin j) X) := by
  have he {D : Type} [Fintype D] [DecidableEq D] (a : ℂ) (U V : Op D) (e : Bit) :
      Soft.grad (a • U) e V = a • Soft.grad U e V := by
    rw [Soft.grad_def,Soft.grad_def,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_comm (sign₂ e)]
  rw [jet,View.gammaAt,View.gammaAt,he (s.t.align s.k i),map_smul,he,smul_smul,mean_smul]
  rfl

theorem jet_swap (i j : Strip) (X : Obs s.t.side) :
    s.jet j i X = -s.jet i j X := by
  rw [jet_raw,jet_raw,raw_skew,mean_neg,mul_neg,mul_comm (s.t.align s.k j)]

theorem jet_star (i j : Strip) {X : Obs s.t.side} (hX : X.IsHermitian) :
    star (s.jet i j X) = -s.jet i j X := by
  rw [jet_raw,star_mul',star_mul',s.t.align_real s.even s.flat,s.t.align_real s.even s.flat,
    ← Wick.mean_star s.plusR,raw_star _ _ hX,mean_neg,mul_neg]

theorem jet_out (hr : r < s.t.side/2) (i j : Strip) {X : Obs s.t.side}
    (hX : Local (s.t.center,false) r X) (ho : r < rad s.t.center (s.t.point i.1)) :
    s.jet i j X = 0 := by
  have he : s.t.pin i ∉ pins s.t.center r := by
    rw [mem_pins]
    have hh : Patch.cell (s.t.pin i) = s.t.point i.1 := by
      unfold View.pin Wick.point; split <;> rfl
    rw [hh]
    exact ho.not_ge
  have hh := Soft.grad_zero.mpr ((Soft.input_test s.big hr hX s.k).small _ he)
  rw [jet_raw,testJet,hh,map_zero,mean,mul_zero,trace_zero,mul_zero]

end Sample

end PlaneSpin
end Kitaev
