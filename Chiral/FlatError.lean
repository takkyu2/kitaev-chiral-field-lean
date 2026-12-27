module

public import Chiral.SeedFirst

/-!
# Keeping only the inverse-length error after projection to zero flux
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

def FlatError (X Y : Obs L) (d : ℝ) :=
  (L:ℝ)*‖flat L * X * flat L - flat L * Y * flat L‖ ≤ d

namespace FlatError

theorem of_eq (he : flat L * X * flat L = flat L * Y * flat L) : FlatError X Y 0 := by
  simp only [FlatError,he,sub_self,norm_zero,mul_zero,le_refl]

theorem of_norm (he : (L:ℝ)*‖X-Y‖ ≤ d) : FlatError X Y d := by
  rw [FlatError,← sub_mul,← mul_sub]
  exact (mul_le_mul_of_nonneg_left (compress_norm (flat_proj _) _) (by positivity)).trans he

theorem nn (hx : FlatError X Y d) : 0 ≤ d :=
  le_trans (by positivity : 0 ≤ (L:ℝ) * ‖flat L * X * flat L - flat L * Y * flat L‖) hx

theorem mono (hx : FlatError X Y u) (hu : u ≤ v) : FlatError X Y v := le_trans hx hu

theorem plus (hx : FlatError X Y u) (hy : FlatError Z T v) : FlatError (X+Z) (Y+T) (u+v) := by
  simp only [FlatError,mul_add,add_mul] at *
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg L)).trans
  rw [mul_add]
  exact add_le_add hx hy

theorem minus (hx : FlatError X Y u) (hy : FlatError Z T v) : FlatError (X-Z) (Y-T) (u+v) := by
  simp only [FlatError,mul_sub,sub_mul] at *
  rw [sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg L)).trans
  rw [mul_add]
  exact add_le_add hx hy

theorem step (hx : FlatError X Y u) (hy : FlatError Y Z v) : FlatError X Z (u+v) := by
  apply (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub _ (flat L * Y * flat L) _) (Nat.cast_nonneg L)).trans
  rw [mul_add]
  exact add_le_add hx hy

theorem scaled (hx : FlatError X Y u) (hz : |v| ≤ 1) : FlatError (v • X) (v • Y) u := by
  rw [FlatError,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,← smul_sub,
    norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) hz).trans hx

theorem shift (hx : FlatError X Y u) (Z : Obs L) : FlatError (X-Z) (Y-Z) u := by
  simpa only [add_zero] using hx.minus (of_eq (X := Z) (Y := Z) rfl)

theorem change (hx : FlatError X Y u)
    (h₁ : flat L * Z * flat L = flat L * X * flat L)
    (h₂ : flat L * Y * flat L = flat L * T * flat L) : FlatError Z T u := by
  rw [FlatError,h₁,← h₂]
  exact hx

theorem vary (he : (L:ℝ)*|u-v| ≤ w) (hx : ‖X‖ ≤ d) :
    FlatError (u • X) (v • X) (w*d) := by
  apply of_norm
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul he hx (norm_nonneg _) (by exact le_trans (by positivity) he)

end FlatError

end PlaneSpin
end Kitaev
