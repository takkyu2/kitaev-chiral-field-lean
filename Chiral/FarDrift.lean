module

public import Chiral.FilterCompare
public import Chiral.SilentOrbit
public import Chiral.PhysicalCone

/-!
# Polynomial drift for a change in three distant bonds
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

open Propagation

theorem arm_piece (i : Site L) (a : Axis) : Piece i 1 (arm i a) 1 :=
  ((Piece.single i a (by simp)).mul (Piece.single _ a (neighbor_rad i a))).mono (by norm_num)

theorem ends_piece (i : Site L) (a : Axis) : Piece i 1 (Coupled.ends i a) 2 :=
  ((Piece.single i a (by simp)).add (Piece.single _ a (neighbor_rad i a))).mono (by norm_num)

theorem loose_piece (i : Site L) : Piece i 1 (loose i) 3 :=
  (Piece.sum (arm_piece i)).mono (by simp [Axis])

theorem far_comm (hx : Piece i 1 X 3) (hr : r+1 < rad i.1 j.1) (Y : Obs L) :
    ‖bracket X Y‖ ≤ 6 * ‖loss j r Y‖ := by
  have hc := hx.loc.far (cut_spec j r Y).1 (by omega)
  have he : bracket X Y = bracket X (loss j r Y) := by
    change _ = bracket X (Y-Propagation.cut j r Y)
    rw [bracket,bracket,mul_sub,sub_mul,hc.eq]
    abel
  rw [he]
  apply (bracket_le _ _).trans
  exact mul_le_mul_of_nonneg_right (by linarith [hx.size]) (norm_nonneg _)

def distantPrice (v : ℝ) (n : ℕ) :=
  4^n*(24*totalBill*poly n+24*(Propagation.front v)^n)

theorem distant_nn (hv : 0 ≤ v) (n : ℕ) : 0 ≤ distantPrice v n := by
  have := bill_nonneg
  have := poly_pos n
  unfold distantPrice Propagation.front
  positivity

theorem distant_cost (hv : 0 ≤ v) (h : 0 ≤ w) (hw : w ≤ 2)
    (hr : L ≤ 4*(r+1)) (n : ℕ) :
    6*(early n r w+late n r v w*|u|^n) ≤
      distantPrice v n/(L:ℝ)^n + distantPrice v n/(L:ℝ)^n*|u|^n := by
  have hl : (L:ℝ) ≤ 4*((r:ℝ)+1) := by exact_mod_cast hr
  have hx : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp := pow_le_pow_left₀ hx.le hl n
  rw [mul_pow] at hp
  have ht := bill_nonneg
  have ha := poly_pos n
  have hb : 0 ≤ Propagation.front v := by unfold Propagation.front; positivity
  have hh (c : ℝ) (hc : 0 ≤ c) : 6*(2*w*c/((r:ℝ)+1)^n) ≤ 4^n*(24*c)/(L:ℝ)^n := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ 6*(2*w*c) by positivity)).trans
    have hu := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ c*4^n*((r:ℝ)+1)^n by positivity)
    linarith only [hu]
  have hc : 0 ≤ 24*totalBill*poly n := by positivity
  have hd : 0 ≤ 24*(Propagation.front v)^n := by positivity
  rw [mul_add,← mul_assoc 6,distantPrice,mul_add,add_div]
  apply add_le_add
  · rw [early,mul_assoc (2*w) totalBill]
    apply (hh _ (mul_nonneg ht ha.le)).trans
    rw [← mul_assoc 24]
    exact le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_right ((hh _ (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))) (by positivity)

end PlaneSpin
end Kitaev
