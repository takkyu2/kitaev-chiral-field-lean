module

public import Chiral.WindowCompare
public import Chiral.DyadicMask
public import Chiral.Agreement

/-!
# Operator-norm decay of the cutoff uniformly in all flux backgrounds
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch
open scoped MatrixOrder

structure MaskCost (n : ℕ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  poly : ∀ t, 0 < t → ∀ m, 0 < m → n ≤ m → Approx m (mask t) (C/(t*m)^n)

theorem mask_cost_exists {n : ℕ} (hn : 0 < n) : ∃ C, MaskCost n C := by
  obtain ⟨C,hc,he⟩ := rapid_mask hn
  exact ⟨C,hc,he⟩

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {x y κ t C : ℝ} {j m r s n : ℕ} {D : Op (Pin L)}

theorem MaskCost.wider (h : MaskCost n C) (hm : 0 < m) (hn : n ≤ m) (ht : 0 < t)
    {u : ℝ} (hu : t ≤ u) : Approx m (mask u) (C/(t*m)^n) := by
  have hc := h.pos
  apply (h.poly u (ht.trans_le hu) m hm hn).mono
  gcongr

theorem matrix_bounded (hx : Near x) (hy : Near y) (hm : |κ| ≤ 1) (g : Gauge L) :
    ‖matrix g x y κ‖ ≤ 10 :=
  generator_norm hx hy hm (shift_unit _ _) (shift_unit _ _)

theorem matrix_rows (hL : 2 ≤ L) (p : Cell L) (r : ℕ) (g : Gauge L) (x y κ : ℝ) :
    Agree p r 2 (matrix g x y κ) (matrix g x y κ) := by
  have hc := far_corner hL (show 0 < L/2 by omega) (p,false)
  exact ⟨(matrix_agree hc (fun _ => 0) g x y κ).spread,fun _ _ _ => rfl⟩

def high (g : Gauge L) (x y κ u : ℝ) :=
  (chart (matrix_star g x y κ)).eval (mask (2*u))

theorem high_unit (g : Gauge L) (x y κ u : ℝ) : ‖high g x y κ u‖ ≤ 1 := Chart.norm_mask _ _

theorem high_range (ht : 0 < t) (g : Gauge L) (x y κ : ℝ) (j : ℕ) :
    modeFilter g x y κ t j * high g x y κ (threshold t j) = high g x y κ (threshold t j) :=
  mask_pair _ (threshold_pos ht j) le_rfl

theorem MaskCost.tail (h : MaskCost n C) (hL : 2 ≤ L) (hx : Near x) (hy : Near y)
    (hk : |κ| ≤ 1) (hm : 0 < m) (hn : n ≤ m) (ht : 0 < t)
    (hr : s+2*m ≤ r) {u : ℝ} (hu : t ≤ u) (p : Cell L) (g : Gauge L) :
    ‖(1-pad p r)*(chart (matrix_star g x y κ)).eval (mask u)*pad p s‖ ≤ C/(t*m)^n :=
  window_tail _ (matrix_bounded hx hy hk g) (matrix_rows hL p r g x y κ)
    hr (div_nonneg h.pos (by positivity)) (h.wider hm hn ht hu)

theorem previous_radius (r : ℕ) {k j : ℕ} (hk : k < j) :
    16*radius r k ≤ radius r j := by
  apply le_trans _ (radius_inc r hk)
  rw [radius,radius,pow_succ]
  exact le_of_eq (by ring)

end Shell
end Kitaev
