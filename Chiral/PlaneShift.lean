module

public import Chiral.PlaneStable
public import Chiral.PlaneFree

/-!
# A fixed free resolvent preserving each degree bound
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

variable {B D X : Field} {a b : ℝ} {n : ℕ}

theorem real_smul (b : ℝ) (X : Field) : (b:ℂ) • X = b • X := by
  funext p
  rw [Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]

theorem Fits.real {S : Field → Prop} (h : Fits S X) (hs : Linear S) (a : ℝ) :
    Fits S (a • X) := by rw [← real_smul]; exact h.scale hs _

theorem shifted_bound (ha : 0 ≤ a) (ht : ∀ p, ‖B p‖ ≤ b⁻¹) (p : Point) :
    ‖(a • B) p‖ ≤ a/b := by
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ha,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (ht p) ha

theorem resolvent_identity {H : Field} (hb : B * (H + D) = 1) (hg : H * X = 1) (V : Field) :
    X * V = B * V + (B * D) * (X * V) := by
  calc
    X * V = B * (H+D) * (X * V) := by rw [hb,one_mul]
    _ = _ := by rw [mul_add,add_mul,mul_assoc B H,← mul_assoc H,hg,one_mul]

theorem scalar_identity {H : Field} (hb : B * (H + a • (1:Field)) = 1)
    (hg : H * X = 1) (V : Field) :
    X * V = B * V + (a • B) * (X * V) := by
  simpa only [mul_smul_comm,mul_one] using resolvent_identity hb hg V

theorem fit_four (h : Fits (Layer n) X) : Fits (Layer n) (freeInv 4 * X) := by
  have hu := Fits.uniform h fun _ => Layer.uniform
  have ht := uniform_bound (free_bound (by norm_num : (0:ℝ) < 4))
  have hb : 0 ≤ far n - 4 := by unfold far; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : freeInv (far n) * (freePlus 4 + (far n-4) • (1:Field)) = 1 := by
    rw [freePlus,add_assoc,← add_smul,show 4+(far n-4) = far n by ring,← freePlus]
    exact free_left (far_pos n)
  refine solve_fit (linear_layer n) (ht.mul hu) (fit_far h) ?_
    (shifted_bound hb (free_bound (far_pos n)))
    ((div_lt_one (far_pos n)).mpr (by linarith)) (scalar_identity he (free_right (by norm_num)) X)
  intro V hv
  rw [smul_mul_assoc]
  exact (fit_far hv).real (linear_layer n) _

theorem stable_free : Stable (freeInv 4) := by
  intro X hx
  apply Fits.left hx (uniform_bound (free_bound (by norm_num : (0:ℝ) < 4)))
  rintro V ⟨n,hv⟩
  exact (fit_four (exact_fit hv)).mono (fun Y hy => ⟨n,hy⟩)

end Plane

end Defect
end Kitaev
