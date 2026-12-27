module

public import Chiral.Probe
public import Chiral.BlockWeight

/-!
# Uniform control of all translates of a large ball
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

def Watches (p : Cell L) (B s n : ℕ) (X : Obs L) (a : ℝ) :=
  ∀ q, weightAt p B s n q * ‖probe q B X‖ ≤ a

theorem Watches.nn (h : Watches p B s n X a) : 0 ≤ a :=
  (mul_nonneg (weightAt_nn _ _ _ _ _) (norm_nonneg _)).trans (h p)

def factor (k n : ℕ) := (2*((k:ℝ)+1))^n * ((k:ℝ)+1)^2

theorem one_factor (k n : ℕ) : 1 ≤ factor k n := by
  unfold factor
  have := Nat.cast_nonneg (α := ℝ) k
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))

theorem Watches.approach (h : Watches p B s n X a) (hB : 0 < B)
    (ho : rad o q ≤ (k+1)*B) (hl : Local (q,false) (k*B) Y) :
    weightAt p B s n o * ‖bracket Y X‖ ≤ 8*factor k n*‖Y‖*a := by
  have ha := h.nn
  have hb := weightAt_nn p B s n o
  have he := probe_cover (net q B k) hl (fun _ h => net_cover hB h) X
  have hu (z) (hz : z ∈ net q B k) :
      weightAt p B s n o * ‖probe z B X‖ ≤ (2*((k:ℝ)+1))^n * a := by
    apply (mul_le_mul_of_nonneg_right (weightAt_meet p s n ho hz) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z) (by positivity)
  have ht := Finset.sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul,← Finset.mul_sum] at ht
  have hv := ht.trans (mul_le_mul_of_nonneg_right (net_card q B k)
    (by positivity : 0 ≤ (2*((k:ℝ)+1))^n * a))
  apply (mul_le_mul_of_nonneg_left he hb).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*‖Y‖)).trans_eq (by unfold factor; ring)

theorem Watches.ball (hl : Local (p,false) s X) (B n : ℕ) :
    Watches p B s n X (2*‖X‖*(2*(B:ℝ))^n) := by
  intro q
  by_cases hd : s+B < rad p q
  · rw [probe_zero hl hd,norm_zero,mul_zero]; positivity
  rw [mul_comm]
  have he : weightAt p B s n q ≤ (2*(B:ℝ))^n := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show B+(rad p q-s) ≤ 2*B by omega)
  exact mul_le_mul (probe_norm _ _ _) he (weightAt_nn _ _ _ _ _) (by positivity)

end Scale
end Kitaev
