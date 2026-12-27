module

public import Chiral.WalkAnchors

/-!
# Propagation of the full rounding and finite-size errors to the first odd moment
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Scan

def checkDown (k : ℕ) (a b c : Box) : Bool :=
  let A := (2*k+3:ℤ)^2
  let B := 10*(2*k+3:ℤ)*(2*k+5)+12
  let C := 9*(2*k+5:ℤ)^2
  decide (k ≤ 128) && decide
    (1+|A*a.1 - B*b.1 + C*c.1| + B*b.2 + C*c.2 ≤ A*a.2)

theorem propagation (hL : 10^430 ≤ L) {k : ℕ} {a b c : Box}
    (h : checkDown k a b c = true)
    (hb : Holds (oddMean L (k+1)) b) (hc : Holds (oddMean L (k+2)) c) :
    Holds (oddMean L k) a := by
  simp only [checkDown,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : 1 + |alpha k * (a.1:ℝ) - beta k * b.1 + gamma k * c.1| +
      beta k * b.2 + gamma k * c.2 ≤ alpha k * a.2 := by
    unfold alpha beta gamma
    exact_mod_cast h.2
  have hh := mul_le_mul_of_nonneg_left (odd_recurrence hL h.1) prec_pos.le
  rw [← abs_of_pos prec_pos,← abs_mul,abs_of_pos prec_pos] at hh
  have hh' := hh.trans (show precision * (1/10^200) ≤ 1 by norm_num [precision,base])
  have hn := mul_le_mul_of_nonneg_left hb (by unfold beta; positivity : 0 ≤ beta k)
  have hm := mul_le_mul_of_nonneg_left hc (by unfold gamma; positivity : 0 ≤ gamma k)
  have ht := le_abs_self (alpha k * (a.1:ℝ) - beta k * b.1 + gamma k * c.1)
  have hu := neg_le_abs (alpha k * (a.1:ℝ) - beta k * b.1 + gamma k * c.1)
  rw [← abs_of_pos (show 0 < beta k by unfold beta; positivity),← abs_mul,
    abs_of_pos (show 0 < beta k by unfold beta; positivity)] at hn
  rw [← abs_of_pos (show 0 < gamma k by unfold gamma; positivity),← abs_mul,
    abs_of_pos (show 0 < gamma k by unfold gamma; positivity)] at hm
  unfold rule at hh'
  rw [Holds,abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by unfold alpha; positivity : 0 < alpha k) <;>
    linarith only [ha,ht,hu,(abs_le.mp hh').1,(abs_le.mp hh').2,(abs_le.mp hn).1,
      (abs_le.mp hn).2,(abs_le.mp hm).1,(abs_le.mp hm).2]

def chain : ℕ → List Box → Bool
  | k,a::b::c::t => checkDown k a b c && chain (k+1) (b::c::t)
  | k,[a,b] => decide (k = 60 ∧ a = start0 ∧ b = start1)
  | _,_ => false

def Tracks (L : ℕ) [NeZero L] : ℕ → List Box → Prop
  | _,[] => True
  | k,a::t => Holds (oddMean L k) a ∧ Tracks L (k+1) t

set_option exponentiation.threshold 512 in
theorem chain_ok (hL : 10^430 ≤ L) (t : List Box) (k : ℕ) (h : chain k t = true) :
    Tracks L k t := by
  induction t generalizing k with
  | nil => simp [Tracks]
  | cons a t ih =>
    match t with
    | [] => simp [chain] at h
    | [b] =>
      simp only [chain,decide_eq_true_eq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨ha,hb⟩ := anchors ((by norm_num : (1601:ℕ) < 10^430).trans_le hL)
      exact ⟨ha,hb,trivial⟩
    | b::c::t =>
      simp only [chain,Bool.and_eq_true] at h
      have hh := ih _ h.2
      rw [Tracks] at hh
      have hc := hh.2
      rw [Tracks] at hc
      exact ⟨propagation hL h.1 hh.1 hc.1,hh⟩

theorem downward_checked : chain 0 bounds = true := by decide +kernel

theorem track_odd (hL : 10^430 ≤ L) : Tracks L 0 bounds :=
  chain_ok hL _ _ downward_checked

end Scan

end Defect
end Kitaev
