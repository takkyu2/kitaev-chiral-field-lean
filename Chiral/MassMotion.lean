module

public import Chiral.ResponseMotion
public import Chiral.StarMotion

/-!
# A fixed open patch with strictly positive microscopic mass coefficient
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {r n m : ℕ}
variable {x y κ a b τ d u ε : ℝ} {z w : ℂ} {P Q X Y : Obs L}

variable {s : Sample x y} {t : View} {k : Gauge t.side} {i j : Strip} {o q : Tile}
variable {A B : Family} {l f h e : Bool}

variable {M N : Table}

open Scale Propagation
variable {δ c v u' : ℝ}

def nodePrice := 10^23*starBill cutEnergy 10+4160*starVariation cutEnergy 6
def topMass := 4160*starBill cutEnergy 6

theorem starTable_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b)
    (hδ : 0 < stepSize x y a b) (e l f h : Bool) :
    ‖starTable x y e l f h-starTable a b e l f h‖ ≤ nodePrice*stepSize x y a b :=
  (star_sound hx hy cutEnergy_pos).move (star_sound ha hb cutEnergy_pos)
    hx hy ha hb hδ (star_local hx hy cutEnergy_pos 10)
    (star_move_view hx hy ha hb cutEnergy_pos 6) e l f h

theorem imbalance_move (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b)
    (hδ : 0 < stepSize x y a b) :
    |(imbalance (starTable x y)).re-(imbalance (starTable a b)).re| ≤
      2*nodePrice*stepSize x y a b := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [imbalance,imbalance,sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  rw [two_mul,add_mul]
  exact add_le_add (starTable_move hx hy ha hb hδ false true true true)
    (starTable_move hx hy ha hb hδ false false true false)

theorem mass_eq (hx : Near x) (hy : Near y) :
    fieldMass x y * (-8*Bloch.strength x y) = (imbalance (starTable x y)).re :=
  div_mul_cancel₀ _ (by linarith [(strength_bounds hx hy).1])

def massLip := 1 + |nodePrice|+80*|topMass|

theorem massLip_pos : 0 < massLip := by unfold massLip; positivity

theorem fieldMass_lip (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b) :
    |fieldMass x y-fieldMass a b| ≤ massLip*stepSize x y a b := by
  have hp := step_nn x y a b
  rcases hp.eq_or_lt with h|h
  · have he : x = a := sub_eq_zero.mp (abs_eq_zero.mp (by
      unfold stepSize at h; linarith [abs_nonneg (x-a),abs_nonneg (y-b)]))
    have hf : y = b := sub_eq_zero.mp (abs_eq_zero.mp (by
      unfold stepSize at h; linarith [abs_nonneg (x-a),abs_nonneg (y-b)]))
    rw [← h,mul_zero,he,hf,sub_self,abs_zero]
  have he : 8 ≤ |-8*Bloch.strength x y| :=
    (le_trans (by linarith [(strength_bounds hx hy).1]) (neg_le_abs _))
  have hh := imbalance_move hx hy ha hb h
  rw [← mass_eq hx hy,← mass_eq ha hb] at hh
  let V := fieldMass x y-fieldMass a b
  have hi : V*(-8*Bloch.strength x y) =
      fieldMass x y*(-8*Bloch.strength x y)-fieldMass a b*(-8*Bloch.strength a b)
      + 8*fieldMass a b*(Bloch.strength x y-Bloch.strength a b) := by
    unfold V; ring
  have ht := mul_le_mul_of_nonneg_left he (abs_nonneg V)
  rw [← abs_mul,hi] at ht
  have hu := abs_add_le
      (fieldMass x y*(-8*Bloch.strength x y)-fieldMass a b*(-8*Bloch.strength a b))
      (8*fieldMass a b*(Bloch.strength x y-Bloch.strength a b))
  rw [abs_mul (8*fieldMass a b),abs_mul 8,abs_of_pos (by norm_num : (0:ℝ) < 8)] at hu
  have hv : |fieldMass a b| ≤ |topMass| :=
    (fieldMass_bound ha hb).trans (le_abs_self _)
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
    (strength_move hx hy ha hb) (abs_nonneg _) (by positivity)
  have hs := mul_le_mul_of_nonneg_right (le_abs_self nodePrice) hp
  change |V| ≤ (1+|nodePrice|+80*|topMass|)*stepSize x y a b
  linarith only [ht,hu,hh,hw,hs,hp,mul_nonneg (abs_nonneg nodePrice) hp]

def patchRadius := min (1/10) (1/massLip)

theorem patchRadius_pos : 0 < patchRadius :=
  lt_min (by norm_num) (div_pos one_pos massLip_pos)

theorem fieldMass_open (h : stepSize x y 1 1 ≤ patchRadius) :
    Near x ∧ Near y ∧ 487 ≤ fieldMass x y ∧ fieldMass x y ≤ 929 := by
  obtain ⟨ht,hs⟩ := le_min_iff.mp h
  have h₀ : |x-1| ≤ 1/10 := (le_add_of_nonneg_right (abs_nonneg (y-1))).trans ht
  have h₁ : |y-1| ≤ 1/10 := (le_add_of_nonneg_left (abs_nonneg (x-1))).trans ht
  rw [abs_le] at h₀ h₁
  have hx : Near x := ⟨by linarith,by linarith⟩
  have hy : Near y := ⟨by linarith,by linarith⟩
  have hh := fieldMass_lip hx hy near_one near_one
  rw [le_div_iff₀ massLip_pos] at hs
  rw [abs_le] at hh
  obtain ⟨hu,hv⟩ := fieldMass_certified
  exact ⟨hx,hy,by linarith,by linarith⟩

end PlaneSpin
end Kitaev
