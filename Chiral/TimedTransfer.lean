module

public import Chiral.ReachCut
public import Chiral.TimedWalk

/-!
# Preservation of one spatial moment at arbitrary times
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

variable {T S : Obs L → Obs L} {d e g z : ℝ}

def Travels (A : Obs L) (n : ℕ) (g v c : ℝ) :=
  ∀ {p : Cell L} {X : Obs L} {a : ℝ}, Envelope p n X a v → ∀ t,
    Envelope p n (evolve A t X) (c*a) (v * elapsed g t ^ 4)

theorem Timed.travels (h : Timed A (n+m+8) d e) (hm : 8 ≤ m) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 1 ≤ u) (hs : e ≤ u*g) (hc : 1 ≤ c) (hp : 6*u ≤ c^(n+m+8))
    (hb : 3*u*c*d ≤ v) (hv : (3*u*c*d)^(m+8) ≤ v^m) :
    Travels A n g v (cutCost n m) := by
  intro p X a hx t
  have h₀ : 0 ≤ 3*u*c*d := by positivity
  have h₁ := h₀.trans hb
  have h₂ := elapsed_one g t
  have h₃ := zero_le_one.trans h₂
  have hh := h.long (by omega) hd he hu hs hc hp t
  have hr : (elapsed g t^2)^(m+8) ≤ (elapsed g t^4)^m := by
    rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ h₂ (by omega)
  apply hh.cut (by positivity) _ _ (hx.mono h₁ le_rfl
    (le_mul_of_one_le_right h₁ (one_le_pow₀ h₂)))
  · exact mul_le_mul hb (pow_le_pow_right₀ h₂ (by decide)) (by positivity) h₁
  rw [mul_pow,mul_pow v]
  exact mul_le_mul hv hr (by positivity) (by positivity)

theorem Travels.short (h : Travels A n g v c) (hx : Envelope p n X a v) (ht : g*|t| ≤ 1) :
    Envelope p n (evolve A t X) (c*a) v := by
  simpa only [elapsed,max_eq_left ht,one_pow,mul_one] using h hx t

def weight (n r : ℕ) (v a : ℝ) := a*v^n / ((r:ℝ)+1)^n

theorem weight_nn (hv : 0 ≤ v) (ha : 0 ≤ a) (n r : ℕ) : 0 ≤ weight n r v a := by
  unfold weight; positivity

theorem Travels.tail (h : Travels A n g v c) (hx : Envelope p n X a v) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (r : ℕ) (t : ℝ) :
    ‖loss (p,false) r (evolve A t X)‖ ≤ weight n r v (c*a) +
      (weight n r v (c*a) * g^(4*n)) * |t|^(4*n) := by
  have ha := hx.nn
  have hw := weight_nn hv (mul_nonneg hc ha) n r
  rcases le_total (g*|t|) 1 with ht|ht
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [weight,le_div_iff₀ (by positivity)]
    exact (h.short hx ht).tail _
  apply le_add_of_nonneg_of_le hw
  have hh := (h hx t).tail r
  rw [elapsed,max_eq_right ht,mul_pow,← pow_mul,mul_pow] at hh
  rw [weight,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

end Scale
end Kitaev
