module

public import Chiral.FormControl

/-!
# Stability of the third-to-fourth gap from the accumulated form bound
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

theorem Control.levels (h : Control H (K-H) a b) (hh : H.IsHermitian) (hk : K.IsHermitian)
    (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∃ r : ℝ, ∀ k, k+1 ≤ Fintype.card d →
      E H (k+1)+r-(a*(E H (k+1)-E H 1)+b) ≤ E K (k+1) ∧
      E K (k+1) ≤ E H (k+1)+r+(a*(E H (k+1)-E H 1)+b) := by
  obtain ⟨r,hl,hr⟩ := h.affine
  refine ⟨r,fun k hd => ⟨?_,?_⟩⟩
  · exact le_trans (le_of_eq (by ring)) (lower_affine hh hk (sub_nonneg.mpr hu) hd hl)
  exact (upper_affine hh hk (by linarith) hd hr).trans_eq (by ring)

def spacing (H : Op d) := E H 4 - E H 3
def extent (H : Op d) := E H 4 - E H 1

theorem Control.compare (h : Control H (K-H) a b) (hh : H.IsHermitian)
    (hk : K.IsHermitian) (hd : 4 ≤ Fintype.card d) (ha : 0 ≤ a) (hu : a ≤ 1) :
    |spacing K-spacing H| ≤ 2*a*extent H+2*b := by
  obtain ⟨r,hr⟩ := h.levels hh hk ha hu
  obtain ⟨h₃,h₃'⟩ := hr 2 (by omega)
  obtain ⟨h₄,h₄'⟩ := hr 3 hd
  have he := mul_le_mul_of_nonneg_left (E_mono hh (by decide : 1 ≤ 3) (by decide) hd) ha
  norm_num only [Nat.reduceAdd] at *
  unfold spacing extent
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Clear (H : Op d) (g : ℝ) : Prop where
  herm : H.IsHermitian
  dim : 4 ≤ Fintype.card d
  pos : 0 < g
  width : E H 3-E H 1 ≤ g
  gap : 8*g ≤ E H 4-E H 1

theorem Clear.lower (h : Clear H g) (hk : K.IsHermitian) (hc : Control H (K-H) a b)
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (hb : b ≤ g) : 2*g ≤ spacing K := by
  have he := (abs_le.mp (hc.compare h.herm hk h.dim ha (by linarith))).1
  have hv : 0 ≤ extent H := (show 0 ≤ 8*g by linarith [h.pos]).trans h.gap
  have hh := mul_le_mul_of_nonneg_right hu hv
  unfold spacing extent at *
  linarith only [he,hh,h.pos,h.gap,h.width,hb]

theorem Clear.lower_dress (h : Clear H g) (hk : K.IsHermitian) (hv : U ∈ unitary (Op d))
    (hc : Control H (dress (star U) K-H) a b)
    (ha : 0 ≤ a) (hu : a ≤ 1/8) (hb : b ≤ g) : 2*g ≤ spacing K := by
  simpa only [spacing,E_dress (star_unit hv)] using h.lower (dress_herm _ hk) hc ha hu hb

end FinalStep
end Kitaev
