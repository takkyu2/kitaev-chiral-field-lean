module

public import Chiral.ConePrice
public import Chiral.WaveResponse
public import Chiral.LongLift

/-!
# Uniform second and fourth order spin costs on the original torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

open Scale
variable {X P : Obs L} {m A B v : ℝ} {D N l : ℕ}
set_option synthInstance.maxSize 1024

theorem SpinWindow.clipped (h : SpinWindow L x y κ t u)
    (ht : t ≤ 1) (hr : 2*core N t < L/2) (hs : s ≤ outer N t)
    (hc : Precise D l N t) : s < L/2 ∧ 1 ≤ L*t := by
  have hp := h.positive
  have hN := hc.1
  have he := Nat.le_mul_of_pos_left (outer N t) (show 0 < 16*N by omega)
  change outer N t ≤ core N t at he
  have hv := (outer_le hN hp ht).2.1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hy := (div_le_iff₀ hp).mp (hv.trans (show (outer N t:ℝ) ≤ L by exact_mod_cast (by omega : outer N t ≤ L)))
  exact ⟨by omega,hn.trans hy⟩

theorem second_gain (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (ht : t ≤ 1) (hL : 1 ≤ L*t) (hs : s < L/2) (hX : Local (p,false) s X)
    (hm : scaledErr s t 0 ≤ 1/80) :
    ‖centered k p P (hardAt k x y κ t) X‖ ≤ gain s t * ‖X‖ := by
  have hv := vary_price s h.positive le_rfl
  have he := mask_nuclear h.even (hp.present hn).1 h.nz h.x_near h.y_near h.positive ht hL
    (by linarith : variation s t 0 ≤ 1/2) p
  exact (spin_second (by have := h.size; omega) h.even h.x_near h.y_near h.nz hp hn h.positive
    hs hX he (restricted _)).trans (mul_le_mul_of_nonneg_right (second_price s t) (norm_nonneg X))

theorem fourth_gain (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hx : Near x₀) (hy : Near y₀) (he : |x₀-x|+|y₀-y| ≤ ε)
    (ht : t ≤ 1) (hL : 1 ≤ L*t) (hs : s < L/2) (hX : Local (p,false) s X)
    (hm : scaledErr s t ε ≤ 1/80) (hQ : AtNodes k x₀ y₀ p s P X m) :
    ‖centered k p P (hardAt k x y κ t) X‖ ≤ gain s t * (m+scaledErr s t ε*‖X‖) := by
  have hε := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans he
  have hv := vary_price s h.positive hε
  obtain ⟨C,E,hb,hc,he'⟩ := mask_packed h.even (hp.present hn).1 h.nz h.x_near h.y_near
    hx hy he h.positive ht hL (by linarith : variation s t ε ≤ 1/2) p
  exact (spin_fourth (by have := h.size; omega) h.even h.x_near h.y_near h.nz hp hn h.positive
    hs hX hb hc (by rw [← he']; exact restricted _) hQ.nn (hQ.nodal hx hy)).trans
      (fourth_price (norm_nonneg _) hQ.nn h.positive hε hm)

end Soft
end Kitaev
