module

public import Chiral.Reach

/-!
# From cones with an initial radius to single-center estimates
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

def cutCost (n m : ℕ) : ℝ := 2+2*2^n+2*2^(n+m+8)

theorem cutCost_two (n m : ℕ) : 2 ≤ cutCost n m := by
  unfold cutCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem Reach.cut (h : Reach T (n+m+8) d) (hd : 0 ≤ d) (hdv : d ≤ v) (hh : d^(m+8) ≤ v^m)
    (hx : Envelope p n X a v) : Envelope p n (T X) (cutCost n m * a) v := by
  have ha := hx.nn
  have hv := hd.trans hdv
  have hf := cutCost_two n m
  refine ⟨(h.norm _).trans_le (hx.norm.trans (le_mul_of_one_le_left ha (by linarith))),fun r => ?_⟩
  rcases le_total ((r:ℝ)+1) v with hr|hr
  · apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    apply (loss_le _ _ _).trans
    rw [h.norm]
    exact mul_le_mul hf hx.norm (norm_nonneg _) (by linarith)
  let s := r/2
  let Y := Propagation.cut (p,false) s X
  have hy := cut_spec (p,false) s X
  have hb : ‖Y‖ ≤ a := hy.2.2.1.trans hx.norm
  have he : (r:ℝ)+1 ≤ 2*((s:ℝ)+1) := by
    exact_mod_cast (show r+1 ≤ 2*(s+1) by unfold s; omega)
  have hg : (r:ℝ)+1 ≤ 2*width s r := by
    unfold width
    exact_mod_cast (show r+1 ≤ 2*(r-s+1) by unfold s; omega)
  have hu : ‖loss (p,false) r (T X)‖ ≤ 2*‖loss (p,false) s X‖ + ‖loss (p,false) r (T Y)‖ := by
    apply (norm_le_norm_sub_add _ _).trans
    rw [← map_sub]
    exact add_le_add_left ((loss_le _ _ _).trans_eq (by rw [h.iso]; rfl)) _
  have h₁ : 2*‖loss (p,false) s X‖*((r:ℝ)+1)^n ≤ 2*2^n*a*v^n := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n) (by positivity)).trans
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (hx.tail s) (show (0:ℝ) ≤ 2*2^n by positivity)]
  have h₂ : ‖loss (p,false) r (T Y)‖*((r:ℝ)+1)^n ≤ 2*2^(n+m+8)*a*v^n := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)+1)^(m+8))
    rw [mul_assoc,← pow_add,← Nat.add_assoc]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg _) (by positivity)).trans
    rw [mul_pow,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (h.tail hy.1 (Nat.div_le_self r 2)) (by positivity)).trans
    rw [Nat.add_assoc n m 8,pow_add d n]
    have hl := hh.trans (pow_le_pow_left₀ hv hr m)
    calc
      _ ≤ 2^(n+(m+8))*(2*a*((r:ℝ)+1)^8*(v^n*((r:ℝ)+1)^m)) := by
        have hbc := hy.2.2.1.trans hx.norm
        gcongr
      _ = _ := by rw [pow_add ((r:ℝ)+1)]; ring
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  rw [add_mul,cutCost]
  linarith only [h₁,h₂,show 0 ≤ a*v^n by positivity]

end Scale
end Kitaev
