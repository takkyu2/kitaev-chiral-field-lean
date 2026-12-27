module

public import Chiral.CellBlur

/-!
# Error of moving the slow amplitudes outside the averaging stencil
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

variable {G F : Cell L → Obs L} {U V' : Obs L}

theorem stencil_error (hx : Near x) (hy : Near y) (ha : FlatError X Q u)
    (hb : FlatError Y P v) (hc : FlatError Z T w) :
    FlatError (stencil x y X Y Z) (stencil x y Q P T) (u+(v+w+(u+u))) :=
  ha.plus (((hb.plus hc).minus (ha.plus ha)).scaled
    (by rw [abs_of_nonneg (mix_bounds hx hy).1]; exact (mix_bounds hx hy).2))

theorem error_blur (hx : Near x) (hy : Near y) (hh : ∀ q, FlatError (F q) (G q) d)
    (p : Cell L) : FlatError (cellBlur x y F p) (cellBlur x y G p) (5*d) :=
  (stencil_error hx hy (hh p) (hh _) (hh _)).mono (le_of_eq (by ring))

omit [NeZero L] in
theorem stencil_power (x y z : ℝ) (X Y Z : Obs L) :
    z • stencil x y X Y Z = stencil x y (z • X) (z • Y) (z • Z) := by
  rw [stencil,stencil,smul_add,smul_comm z,smul_sub,smul_add,smul_add]

def amplitude (s : Cell L → ℝ) (n : ℕ) (F : Cell L → Obs L) : Cell L → Obs L :=
  fun p => s p ^ n • F p

theorem error_freeze (hx : Near x) (hy : Near y) (hs : Thermal.Slow s)
    (hh : ∀ p, ‖F p‖ ≤ d) (p : Cell L) (n : ℕ) :
    FlatError (cellBlur x y (amplitude s n F) p)
      (amplitude s n (cellBlur x y F) p) (128*n*d) := by
  simp only [cellBlur,amplitude,stencil_power]
  have ht (q : Cell L) (hq : rad p q ≤ 1) :=
    FlatError.vary (power_step hs (show rad q p ≤ 1 by rwa [rad_symm]) n) (hh q)
  apply (stencil_error hx hy (FlatError.of_eq rfl) (ht _ (offset_rad _ _))
    (ht _ (back_rad _ _))).mono
  exact le_of_eq (by ring)

omit [NeZero L] in
theorem blur_add (x y : ℝ) (F G : Cell L → Obs L) :
    cellBlur x y (F+G) = cellBlur x y F + cellBlur x y G := by
  funext p
  simp only [cellBlur,stencil,Pi.add_apply,smul_add,smul_sub]
  abel

omit [NeZero L] in
theorem cell_herm (hh : ∀ p, (F p).IsHermitian) (x y : ℝ) (p : Cell L) :
    (cellBlur x y F p).IsHermitian :=
  (hh _).add (herm_real (((hh _).add (hh _)).sub ((hh _).add (hh _))) _)

omit [NeZero L] in
theorem amp_herm (hh : ∀ p, (F p).IsHermitian) (s : Cell L → ℝ) (n : ℕ) (p : Cell L) :
    (amplitude s n F p).IsHermitian := herm_real (hh _) _

theorem pass_amp (hh : Pass g x y P r F d) (hs : Thermal.Slow s) (n : ℕ) :
    Pass g x y P r (amplitude s n F) d := by
  have he := hh.scale (f := fun p => (s p^n : ℝ)) (fun p => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact time_power hs _ _)
  simp only [Complex.coe_smul] at he
  exact he

end PlaneSpin
end Kitaev
