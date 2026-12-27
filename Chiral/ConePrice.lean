module

public import Chiral.MaskCostPlane

/-!
# Loss of two powers or three powers of the energy on a short ball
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

variable {A m : ℝ}

def gain (s : ℕ) (t : ℝ) := 10^36*(t*((s:ℝ)+1))^2
def scaledErr (s : ℕ) (t ε : ℝ) := ((s:ℝ)+1)*(8*t+ε)

theorem gain_nn (s : ℕ) (t : ℝ) : 0 ≤ gain s t := by unfold gain; positivity

theorem first_eq (s : ℕ) (t : ℝ) : firstCost s t = 36000000*(t*((s:ℝ)+1)) := by
  unfold firstCost mainCost; ring

theorem second_price (s : ℕ) (t : ℝ) : 64*(4*firstCost s t)^2 ≤ gain s t := by
  rw [first_eq,gain,mul_pow,mul_pow]
  linarith only [sq_nonneg (t*((s:ℝ)+1))]

theorem vary_price (s : ℕ) (ht : 0 < t) (he : 0 ≤ ε) :
    variation s t ε ≤ 40*scaledErr s t ε := by
  unfold variation scaledErr
  push_cast
  linarith

theorem fourth_price (ha : 0 ≤ A) (hm : 0 ≤ m) (ht : 0 < t) (he : 0 ≤ ε)
    (hs : scaledErr s t ε ≤ 1/80) :
    let b := firstCost s t
    let c := restCost s t ε
    4096*b^2*(b+c)^2*A + 4*b^2*m + (128*b+64*c)*c*A ≤
      gain s t * (m + scaledErr s t ε*A) := by
  let b := firstCost s t
  let c := restCost s t ε
  let f := t*((s:ℝ)+1)
  let d := scaledErr s t ε
  have hb : 0 ≤ b := firstCost_nn s ht
  have hc : 0 ≤ c := by unfold c restCost variation firstCost mainCost; positivity
  have hd : 0 ≤ d := by unfold d scaledErr; positivity
  have h₀ : c ≤ 240*d*b := by
    have hv := mul_le_mul_of_nonneg_right (vary_price s ht he) hb
    unfold c restCost
    change _ ≤ 240 * scaledErr s t ε * firstCost s t
    linarith only [hv]
  have h₁ : c ≤ 3*b := h₀.trans (by have : d ≤ 1/80 := hs; nlinarith)
  have h₂ : f^2 ≤ d := by
    have h : f ≤ d := by unfold f d scaledErr; nlinarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith only [h,show d ≤ 1/80 from hs,show 0 ≤ f by unfold f; positivity]
  have h₃ : (b+c)^2 ≤ (4*b)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₄ : 128*b+64*c ≤ 320*b := by linarith
  apply le_trans (b := 4096*b^2*(4*b)^2*A + 4*b^2*m + (320*b)*(240*d*b)*A)
  · gcongr
  change _ ≤ 10^36*f^2*(m+d*A)
  rw [show b = 36000000*f from first_eq _ _]
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ f^2*A),
    show 0 ≤ f^2*m by positivity,show 0 ≤ f^2*d*A by positivity]

end Soft
end Kitaev
