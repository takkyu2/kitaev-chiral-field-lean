module

public import Chiral.Envelope

/-!
# Localized summands at a variable radius and an arbitrary order
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {s r m n j : ℕ}
variable {X Y : Obs L} {u v w a b c : ℝ}

theorem Envelope.of_ball (h : Local (p,false) r X) (hr : (r:ℝ) ≤ v) (ha : ‖X‖ ≤ a) :
    Envelope p n X (2*a) v :=
  .ball h ((Nat.cast_nonneg _).trans hr) (ha.trans (by linarith [norm_nonneg X]))
    (by have := (norm_nonneg _).trans ha; gcongr)

theorem Envelope.weighted (h : Local (p,false) r X) (hv : 0 ≤ v) (hz : 1 ≤ u)
    (hr : (r:ℝ) ≤ u*v) (ha : ‖X‖*u^n ≤ a) : Envelope p n X (2*a) v := by
  have hu : 0 ≤ u := by linarith
  have hy := (le_mul_of_one_le_right (norm_nonneg X) (one_le_pow₀ hz : 1 ≤ u^n)).trans ha
  refine .ball h hv (by linarith [norm_nonneg X]) ?_
  calc
    _ ≤ 2 * ‖X‖ * (u*v)^n := by gcongr
    _ = 2 * (‖X‖*u^n) * v^n := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem Envelope.volume (p : Cell L) (hv : 0 ≤ v) (hu : 1 ≤ u) (hL : (L:ℝ) ≤ u*v)
    (ha : ‖X‖*u^n ≤ a) : Envelope p n X (2*a) v :=
  .weighted (all_local _ _ le_rfl) hv hu hL ha

def fade (n j : ℕ) := ((1:ℝ)/2)^j / (4^j)^n

theorem fade_pos (n j : ℕ) : 0 < fade n j := by unfold fade; positivity

theorem fade_bound (n j : ℕ) : fade n j * ((4:ℝ)^(j+1))^n = 4^n * ((1:ℝ)/2)^j := by
  rw [fade,pow_succ,mul_pow]
  field_simp

theorem fade_next (n j : ℕ) : fade n (j+1) ≤ fade n j := by
  unfold fade
  gcongr ?_ / ?_
  · rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) _

theorem Envelope.step (h : Local (p,false) r X) (hv : 0 ≤ v)
    (hr : (r:ℝ) ≤ (4:ℝ)^(j+1)*v) (ha : ‖X‖ ≤ 2*a*fade n j) :
    Envelope p n X (4*4^n*a*((1:ℝ)/2)^j) v := by
  rw [show 4*4^n*a*((1:ℝ)/2)^j = 2*(2*a*(4^n*((1:ℝ)/2)^j)) by ring]
  apply Envelope.weighted h hv (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) hr
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by rw [mul_assoc,fade_bound])

end Scale
end Kitaev
