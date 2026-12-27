module

public import Chiral.FlatError
public import Chiral.FrozenFilter

/-!
# Slowly varying second and third order terms on the full zero-flux subspace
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

def rawTwo (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) (p : Cell L) :=
  bicom x y cutEnergy (linearAt s J h p) (firstSum s J h)
def rawThree (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) (p : Cell L) :=
  tricom x y cutEnergy (linearAt s J h p) (firstSum s J h) (firstSum s J h)

theorem frozen_two (hx : Near x) (hy : Near y) (hu : Weak J h 1) (hs : Thermal.Slow s)
    (hl : Even L) (hL : 16 < L) (p : Cell L) :
    FlatError (rawTwo x y J h s p) (s p^2 • layout (evenTwo x y J h) L p) freeze₂ := by
  have he := (freeze_root hu hs p).bi hx hy (freeze_nearby hu hs p)
  apply (FlatError.of_norm he).change
  · exact restrict_two _ _ fun _ hd => distant_linear_two hl hd
  rw [bicom_real1,bicom_real2,smul_smul,pow_two,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,two_shape hl hL]

theorem frozen_three (hx : Near x) (hy : Near y) (hu : Weak J h 1) (hs : Thermal.Slow s)
    (hl : Even L) (hL : 16 < L) (p : Cell L) :
    FlatError (rawThree x y J h s p) (s p^3 • (layout (evenThree x y J h) L p +
      Coupled.product h • starAtEdge x y cutEnergy p)) freeze₃ := by
  have he := (freeze_root hu hs p).tri hx hy (freeze_nearby hu hs p) (freeze_nearby hu hs p)
  apply (FlatError.of_norm he).change
  · exact restrict_three _ _ _ fun _ _ hd => distant_linear_three hl hd
  rw [tricom_real1,tricom_real2,tricom_real3,smul_smul,smul_smul,pow_succ,pow_two,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,three_shape hl hL]

end PlaneSpin
end Kitaev
