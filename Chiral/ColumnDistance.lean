module

public import Chiral.CubicBand

/-!
# Operator representatives for errors on the right support of a density matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Bath.Col
open Wick Majorana Coupled
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {T R P A B X Y H : Op d} {D : Ladder d} {E G : Axis → Op d} {a : Axis}
variable {x y z : Col} {v u r b c k : ℝ}

/-- An equality on the physical vacuum with an operator-norm error.
The estimate applies to an arbitrary mixed vacuum state. -/
def Close (R X Y : Op d) (u : ℝ) : Prop := ∃ V : Op d, ‖V‖ ≤ u ∧ (X-Y)*R = V*R

theorem Close.of_eq (he : X*R = Y*R) : Close R X Y 0 :=
  ⟨0,by simp,by rw [sub_mul,he,sub_self,zero_mul]⟩

theorem Close.of_bound (h : ‖X-Y‖ ≤ u) (R : Op d) : Close R X Y u :=
  ⟨X-Y,h,rfl⟩

theorem Close.mono (h : Close R X Y u) (he : u ≤ v) : Close R X Y v :=
  h.imp fun _ hh => ⟨hh.1.trans he,hh.2⟩

theorem Close.symm (h : Close R X Y u) : Close R Y X u := by
  obtain ⟨V,hV,he⟩ := h
  exact ⟨-V,by rwa [norm_neg],by rw [← neg_sub,neg_mul,he,neg_mul]⟩

theorem Close.trans {Z : Op d} (h : Close R X Y u) (h' : Close R Y Z v) :
    Close R X Z (u+v) := by
  obtain ⟨V,hV,he⟩ := h
  obtain ⟨W,hW,hf⟩ := h'
  exact ⟨V+W,(norm_add_le _ _).trans (add_le_add hV hW),by
    rw [add_mul,← he,← hf,← add_mul,sub_add_sub_cancel]⟩

theorem Close.add {F G : Op d} (h : Close R X Y u) (h' : Close R F G v) :
    Close R (X+F) (Y+G) (u+v) := by
  obtain ⟨V,hV,he⟩ := h
  obtain ⟨W,hW,hf⟩ := h'
  exact ⟨V+W,(norm_add_le _ _).trans (add_le_add hV hW),by
    rw [add_mul,← he,← hf,← add_mul,sub_add_sub_comm]⟩

theorem Close.real (h : Close R X Y u) (c : ℝ) :
    Close R (c • X) (c • Y) (|c| * u) := by
  obtain ⟨V,hV,he⟩ := h
  exact ⟨c • V,by rw [norm_smul,Real.norm_eq_abs]; gcongr,by
    rw [← smul_sub,Matrix.smul_mul,he,Matrix.smul_mul]⟩

theorem Close.mul (h : Close R X Y u) (h' : ‖A‖ ≤ v) :
    Close R (A*X) (A*Y) (v*u) := by
  obtain ⟨V,hV,he⟩ := h
  exact ⟨A*V,mul_small h' hV,by rw [← mul_sub,mul_assoc,he,mul_assoc]⟩

theorem Close.gram_error (h : Close R X Y u) (hr : State R) (hb : star B = B)
    (he : Close R (B*A) 0 v) : |gram R B A (X-Y)| ≤ u*v := by
  obtain ⟨V,hV,hx⟩ := h
  obtain ⟨W,hW,hy⟩ := he
  rw [sub_zero] at hy
  rw [gram_symm hr hb,gram_move,gr_left hr (star_one _) hx,gr_right hy]
  exact gr_norm hr hV hW

end Defect.Bath.Col
end Kitaev
