module

public import Chiral.ParityFilter
public import Chiral.HermFilter
public import Chiral.UniformFilter
public import Chiral.Collect
public import Chiral.SpinCorrelation

/-!
# Flux grades of the filtered multilinear terms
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

theorem graded_add (hx : Cross X T a₁) (hy : Cross Y T a₁) : Cross (X+Y) T a₁ := by
  unfold Cross at *
  rw [add_mul,mul_add,smul_add,hx,hy]

theorem graded_real (hx : Cross X T a₁) (v : ℝ) : Cross (v • X) T a₁ := by
  unfold Cross at *
  rw [Matrix.smul_mul,Matrix.mul_smul,hx,smul_comm]

theorem graded_comm (hx : Cross X T a₁) (hy : Cross Y T a₂) :
    Cross (bracket X Y) T (a₁+a₂) := by
  have hu := hx.mul_left hy
  have hv := hy.mul_left hx
  rw [add_comm] at hv
  unfold Cross at *
  rw [bracket,sub_mul,mul_sub,smul_sub,hu,hv]

theorem graded_act (hx : Cross X (Kitaev.mask μ) a₁) (x y : ℝ) (f : ℝ → ℝ) :
    Cross (act (exactH L x y 0) (chosen x y L) f X) (Kitaev.mask μ) a₁ :=
  act_cross (static_all x y L) (chosen_diag x y L)
    (mask_comm (base_W (exchange x y) 0) _).symm hx f

theorem graded_two (hx : Cross X (Kitaev.mask μ) a₁) (hy : Cross Y (Kitaev.mask μ) a₂)
    (x y w : ℝ) : Cross (bicom x y w X Y) (Kitaev.mask μ) (a₁+a₂) :=
  graded_real (graded_comm (graded_add hx (graded_act hx x y _)) (graded_act hy x y _)) _

theorem graded_three (hx : Cross X (Kitaev.mask μ) a₁) (hy : Cross Y (Kitaev.mask μ) a₂)
    (hz : Cross Z (Kitaev.mask μ) a₃) (x y w : ℝ) :
    Cross (tricom x y w X Y Z) (Kitaev.mask μ) (a₁+a₂+a₃) :=
  graded_real (graded_comm (graded_comm (graded_add (graded_add hx hx) (graded_act hx x y _))
    (graded_act hy x y _)) (graded_act hz x y _)) _

theorem vanish_two (hx : Cross X (Kitaev.mask μ) a₁) (hy : Cross Y (Kitaev.mask μ) a₂)
    (he : a₁+a₂ = 1) (x y w : ℝ) : flat L * bicom x y w X Y * flat L = 0 :=
  mask_kill (he ▸ graded_two hx hy x y w)

theorem vanish_three (hx : Cross X (Kitaev.mask μ) a₁) (hy : Cross Y (Kitaev.mask μ) a₂)
    (hz : Cross Z (Kitaev.mask μ) a₃) (he : a₁+a₂+a₃ = 1) (x y w : ℝ) :
    flat L * tricom x y w X Y Z * flat L = 0 :=
  mask_kill (he ▸ graded_three hx hy hz x y w)

end PlaneSpin
end Kitaev
