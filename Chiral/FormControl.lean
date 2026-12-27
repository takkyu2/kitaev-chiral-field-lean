module

public import Chiral.AffineLevels

/-!
# Form estimates modulo arbitrary common energy shifts
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {i j k n : ℕ}
variable {H K D A X Y P Q R U V : Op d} {F G : Frame d}
variable {a b c e f g m r s t u v w ε : ℝ}

def Control (H X : Op d) (a b : ℝ) :=
  ∃ r : ℝ, Bounds (X-r • (1:Op d)) (a • aboveFirst H+b • (1:Op d))

theorem Control.form (h : Bounds X (a • aboveFirst H)) : Control H X a 0 :=
  ⟨0,by simpa using h⟩

theorem Control.error (H : Op d) (hx : X.IsHermitian) (hb : ‖X‖ ≤ b) : Control H X 0 b :=
  ⟨0,by simpa using Bounds.of_norm hx hb⟩

theorem Control.add (h : Control H X a b) (k : Control H Y c e) :
    Control H (X+Y) (a+c) (b+e) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x+y,?_⟩
  rw [add_smul,add_smul,add_smul,show X+Y-(x • (1:Op d)+y • (1:Op d)) =
    X-x • (1:Op d)+(Y-y • (1:Op d)) by abel,add_add_add_comm (a • aboveFirst H)]
  exact hx.add hy

theorem Control.scale (h : Control H X a b) (ht : 0 ≤ t) : Control H (t • X) (t*a) (t*b) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨t*x,?_⟩
  rw [mul_smul,mul_smul,mul_smul,← smul_sub,← smul_add]
  exact ⟨smul_le_smul_of_nonneg_left hx.1 ht,by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left hx.2 ht⟩

theorem Control.mono (h : Control H X a b) (hh : H.IsHermitian) (hu : a ≤ u) (hv : b ≤ v) :
    Control H X u v := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx.mono (add_le_add (smul_le_smul_of_nonneg_right hu (first_lower hh))
    (smul_le_smul_of_nonneg_right hv zero_le_one))⟩

theorem Control.affine (h : Control H (K-H) a b) :
    ∃ r : ℝ, (1-a) • H+(r+a*E H 1-b) • (1:Op d) ≤ K ∧
      K ≤ (1+a) • H+(r-a*E H 1+b) • (1:Op d) := by
  obtain ⟨x,hu,hl⟩ := h
  refine ⟨x,?_,?_⟩
  · rw [← sub_nonneg] at hl ⊢
    convert hl using 1
    unfold aboveFirst
    module
  rw [← sub_nonneg] at hu ⊢
  convert hu using 1
  unfold aboveFirst
  module

end FinalStep
end Kitaev
