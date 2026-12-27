module

public import Chiral.SpinFilter
public import Chiral.EchoFilter

/-!
# Polarization on the three spin axes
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

open Coupled

def bicom (x y w : ℝ) (X Y : Obs L) :=
  (1/2:ℝ) • bracket (X+slow x y w X) (tilt x y w Y)

def tricom (x y w : ℝ) (X Y Z : Obs L) :=
  (1/6:ℝ) • bracket (bracket (X+X+slow x y w X) (tilt x y w Y)) (tilt x y w Z)

def responseStar (x y w : ℝ) (i : Site L) :=
  -six (fun a b c => tricom x y w (Coupled.ends i a) (Coupled.ends i b) (Coupled.ends i c))

structure Additive3 (F : Obs L → Obs L → Obs L → Obs L) : Prop where
  one (X Y Z U) : F (X+Y) Z U = F X Z U + F Y Z U
  two (X Y Z U) : F X (Y+Z) U = F X Y U + F X Z U
  three (X Y Z U) : F X Y (Z+U) = F X Y Z + F X Y U

theorem act_plus (H : Obs L) (D : Frame (Space L)) (f : ℝ → ℝ) (X Y : Obs L) :
    act H D f (X+Y) = act H D f X + act H D f Y := by
  simp only [act,mul_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem tricom_add (x y w : ℝ) : Additive3 (tricom (L := L) x y w) := by
  constructor <;> intros <;>
    simp only [tricom,slow,tilt,channel,Frequency.generator,act_plus,bracket,add_mul,mul_add,
      sub_mul,mul_sub,smul_add,smul_sub] <;> abel

theorem path_add (P R : Obs L) : Additive3 (cubic P R) := by
  constructor <;> intros <;> simp only [cubic,mul_add,add_mul]

def polarize (f : Obs L → Obs L) (X Y Z : Obs L) :=
  f (X+Y+Z) - f (X+Y) - f (X+Z) - f (Y+Z) + f X + f Y + f Z

omit [NeZero L] in
theorem Additive3.mix {F : Obs L → Obs L → Obs L → Obs L} (h : Additive3 F)
    (B : Axis → Obs L) :
    six (fun a b c => F (B a) (B b) (B c)) =
      polarize (fun X => F X X X) (B 0) (B 1) (B 2) := by
  simp [six,distinct,Fin.sum_univ_three,polarize,h.one,h.two,h.three]
  abel


end PlaneSpin
end Kitaev
