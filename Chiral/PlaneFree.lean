module

public import Chiral.PlaneFixed

/-!
# Neumann approximation at a shift depending only on word degree
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def freePlus (b : ℝ) : Field := T + b • (1:Field)
def freeInv (b : ℝ) (p : Point) := (freePlus b p)⁻¹

variable {b : ℝ} {n : ℕ} {r : ℝ} {X : Field}

theorem free_lower (b : ℝ) (p : Point) : b • (1:Spin p) ≤ freePlus b p :=
  le_add_of_nonneg_left (system p).pos

theorem free_bound (hb : 0 < b) (p : Point) : ‖freeInv b p‖ ≤ b⁻¹ :=
  (inverse_control hb (free_lower b p)).2

theorem free_left (hb : 0 < b) : freeInv b * freePlus b = 1 := by
  funext p
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control hb (free_lower b p)).1.isUnit)

theorem free_right (hb : 0 < b) : freePlus b * freeInv b = 1 := by
  funext p
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (inverse_control hb (free_lower b p)).1.isUnit)

theorem expand_inverse (hb : 0 < b) (X : Field) :
    freeInv b * X = b⁻¹ • (X - freeInv b * (T*X)) := by
  have hh := congrArg (· * X) (free_left hb)
  rw [freePlus,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,mul_assoc,one_mul] at hh
  rw [← eq_sub_of_add_eq' hh,inv_smul_smul₀ hb.ne']

def far (n : ℕ) : ℝ := 12*n+4

theorem far_pos (n : ℕ) : 0 < far n := by unfold far; positivity

theorem layer_sub {Y : Field} (hx : Layer n X) (hy : Layer n Y) : Layer n (X-Y) := by
  simpa [sub_eq_add_neg] using (linear_layer n).1 _ _ hx ((linear_layer n).2 (-1) _ hy)

theorem layer_real (b : ℝ) (hx : Layer n X) : Layer n (b • X) := by
  have hh := (linear_layer n).2 (b:ℂ) _ hx
  have he : (b:ℂ) • X = b • X := by funext p; rw [Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
  rwa [he] at hh

theorem approximate_free (k : ℕ) (h : Span n X r) :
    ∃ Y, Layer n Y ∧ ∀ p, ‖(freeInv (far n) * X) p - Y p‖ ≤ (1/2:ℝ)^k * r := by
  have hb := far_pos n
  induction k generalizing X r with
  | zero =>
    refine ⟨0,⟨_,span_zero n⟩,fun p => ?_⟩
    rw [Pi.zero_apply,sub_zero,pow_zero,one_mul]
    exact Col.mul_unit ((free_bound hb p).trans (inv_le_one_of_one_le₀
      (by unfold far; linarith [Nat.cast_nonneg (α := ℝ) n]))) (h.bound p)
  | succ k ih =>
    obtain ⟨Y,hY,he⟩ := ih h.derivative
    refine ⟨_,layer_real (far n)⁻¹ (layer_sub ⟨r,h⟩ hY),fun p => ?_⟩
    rw [expand_inverse hb,Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb.le),Pi.sub_apply,Pi.sub_apply,
      sub_sub_sub_cancel_left,norm_sub_rev,inv_mul_le_iff₀ hb]
    refine (he p).trans ?_
    rw [pow_succ,far]
    linarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k) h.nonneg]

theorem fit_far (h : Fits (Layer n) X) : Fits (Layer n) (freeInv (far n) * X) := by
  apply Fits.left h (uniform_bound (free_bound (far_pos n)))
  rintro Y ⟨s,hs⟩ ε he
  obtain ⟨k,hk⟩ := geometric_cut hs.nonneg (by norm_num : (1/2:ℝ) < 1) he
  obtain ⟨Z,hZ,hg⟩ := approximate_free k hs
  exact ⟨Z,hZ,Eventually.of_forall fun p => (hg p).trans hk⟩

end Plane

end Defect
end Kitaev
