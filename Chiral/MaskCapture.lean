module

public import Chiral.MaskTail
public import Chiral.FlatColumns

/-!
# Uniform high-frequency capture after a physical change of sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {x y κ t C : ℝ} {j m r s n : ℕ} {D : Op (Pin L)}

def spent (C t : ℝ) (n m : ℕ) := C/(t*m)^n

theorem MaskCost.capture (h : MaskCost n C) (hL : 2 ≤ L)
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hm : 0 < m) (hn : n ≤ m) (ht : 0 < t) (hr : 4*m ≤ radius r j)
    (hs : s+2*m ≤ radius r j) (p : Cell L) (g : Gauge L) :
    ‖(1-chosen (modeFilter g x y κ t) (radius r) p j)*
      (high g x y κ (threshold t j) * pad p s)‖ ≤
      4*3^j * spent C (threshold t j) n m := by
  have hv := threshold_pos ht j
  apply Shell.capture g x y κ ht
  · exact (contract_right (Swap.proj_norm (pad_proj p s)) _).trans (high_unit _ _ _ _ _)
  · rw [← mul_assoc,high_range ht]
  · exact div_nonneg h.pos (by positivity)
  · intro l hl
    have := previous_radius r hl
    exact h.tail hL hx hy hk hm hn hv (by omega : radius r l + 2*m ≤ radius r j)
      (threshold_antitone ht hl.le) p g
  rw [← mul_assoc]
  exact h.tail hL hx hy hk hm hn hv hs (by linarith : threshold t j ≤ 2*threshold t j) p g

theorem commute_dress (hu : D ∈ unitary (Op (Pin L))) (hd : Commute D (pad p s)) :
    dress D (pad p s) = pad p s := by rw [dress,hd.eq,mul_assoc,hu.2,mul_one]

theorem MaskCost.flat_capture (h : MaskCost n C) (hL : 2 ≤ L)
    (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hm : 0 < m) (hn : n ≤ m) (ht : 0 < t) (hr : 4*m ≤ radius r j)
    (hs : s+2*m ≤ radius r j)
    (hu : D ∈ unitary (Op (Pin L))) (hd : Commute D (pad p s))
    {R : ℕ} (hR : radius r j ≤ R)
    (ha : Agree p R 2 (matrix k x y κ) (dress D (matrix g x y κ))) :
    ‖(1-dress D (chosen (modeFilter g x y κ t) (radius r) p j))*
      (high k x y κ (threshold t j) * pad p s)‖ ≤
      6*3^j * spent C (threshold t j) n m := by
  let Z := chosen (modeFilter g x y κ t) (radius r) p j
  let B := high k x y κ (threshold t j)
  let W := high g x y κ (threshold t j)
  have hp := proj_dress hu ((cover_modes g x y κ r ht).proj p j)
  have hv := threshold_pos ht j
  have he := h.capture hL hx hy hk hm hn ht hr hs p g
  rw [← norm_dress hu, dress_mul hu,dress_sub,dress_one hu,dress_mul hu,commute_dress hu hd] at he
  have hc := matrix_bounded hx hy hk g
  rw [← norm_dress hu] at hc
  have hh := compare_columns (chart (matrix_star k x y κ)) ((chart (matrix_star g x y κ)).turn hu)
    (matrix_bounded hx hy hk k) hc ha (hs.trans hR) (div_nonneg h.pos (by positivity))
    (h.wider hm hn hv (by linarith : threshold t j ≤ 2*threshold t j))
  rw [Chart.turn_eval,sub_mul] at hh
  have hz := (contract_left (Swap.proj_norm hp.one_sub) _).trans hh
  rw [mul_sub] at hz
  have hb : 0 ≤ spent C (threshold t j) n m := div_nonneg h.pos (by positivity)
  have hc' := le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := j))
  apply (norm_le_norm_sub_add _ ((1-dress D Z)*(dress D W*pad p s))).trans
  apply (add_le_add hz he).trans
  unfold spent at *
  linarith only [hc']

end Shell
end Kitaev
