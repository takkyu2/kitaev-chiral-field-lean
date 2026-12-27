module

public import Chiral.LiftRadius

/-!
# Two volume-independent estimates for the input to the next frequency filter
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

theorem second_lift (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (d : Chart (exactH L x y κ)) (hX : Envelope p (l+D) X A v) (hh : star X = X)
    (ht : t ≤ 1) (hv : 1 ≤ v) (hr : 2*core N t < L/2)
    (hc : Precise D l N t) (hD : 1/(N:ℝ)^D ≤ t^3) (hs : wide N v * (8*t) ≤ 1/80) :
    Lifts (under d u) p X l ((sumCost l+2)*(nodeScale N v t*A)) (64*((N:ℝ)^2/t)) := by
  have hm := h.positive
  have ha := hX.nn
  obtain ⟨hs',hz⟩ := ball_fits hc.1 hm hv (le_refl 0) (by simpa using hs)
  obtain ⟨hl,hL⟩ := h.clipped ht hr hs' hc
  have ht' := scale_limits hc.1 hm hv
  apply long_lift h hp hn d hX hh ht (by linarith) hr hs' (Nat.le_ceil _) hc
  · have he := Propagation.cut_spec (p,false) (ballCut N v) X
    exact (second_gain h hp hn ht hL hl he.1 hz).trans
      (mul_le_mul ht'.1 (he.2.2.1.trans hX.norm) (norm_nonneg _) ((sq_nonneg _).trans ht'.2))
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_right (hD.trans
    ((pow_le_pow_of_le_one hm.le ht (by decide : 2 ≤ 3)).trans ht'.2)) ha

theorem fourth_lift (h : SpinWindow L x y κ t u) (hp : Slice k x y κ P) (hn : P ≠ 0)
    (hx : Near x₀) (hy : Near y₀) (he : |x₀-x|+|y₀-y| ≤ ε)
    (d : Chart (exactH L x y κ)) (hX : Envelope p (l+D) X A v) (hh : star X = X)
    (ht : t ≤ 1) (hv : 1 ≤ v) (hr : 2*core N t < L/2)
    (hc : Precise D l N t) (hD : 1/(N:ℝ)^D ≤ t^3) (hs : wide N v * (8*t+ε) ≤ 1/80)
    (hQ : AtNodes k x₀ y₀ p (ballCut N v) P (clip p (ballCut N v) X) m) :
    Lifts (under d u) p X l ((sumCost l+2)*nodePrice N v t ε A m) (64*((N:ℝ)^2/t)) := by
  have hm := h.positive
  have ha := hX.nn
  have hε := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans he
  obtain ⟨hs',hz⟩ := ball_fits hc.1 hm hv hε hs
  obtain ⟨hl,hL⟩ := h.clipped ht hr hs' hc
  have ht' := scale_limits hc.1 hm hv
  apply long_lift h hp hn d hX hh ht (by linarith) hr hs' (Nat.le_ceil _) hc
  · have hcut := Propagation.cut_spec (p,false) (ballCut N v) X
    have hb := hcut.2.2.1.trans hX.norm
    apply (fourth_gain h hp hn hx hy he ht hL hl hcut.1 hz hQ).trans
    have hw := (wide_le hc.1 hv).2
    have hw' := zero_le_one.trans (wide_le hc.1 hv).1
    have hn := hQ.nn
    unfold nodePrice scaledErr
    have hd := ht'.1
    have := ((sq_nonneg _).trans ht'.2)
    gcongr
  rw [div_eq_mul_one_div,mul_comm]
  exact (mul_le_mul_of_nonneg_right hD ha).trans (scale_error hc.1 hm hv hε ha hQ.nn)

end Soft
end Kitaev
