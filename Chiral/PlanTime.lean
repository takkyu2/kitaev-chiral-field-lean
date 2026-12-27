module

public import Chiral.PowerSlack
public import Chiral.PowerPlan

/-!
# Common time and length inequalities for every transition
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {L N n l j k : ℕ} {a b c x y κ : ℝ}

variable (P : Plan) (h : Base N)

namespace Plan
include h

theorem box_rate (j : ℕ) : Cost N (P.radius N j) (P.box j) := h.exponent _
theorem length_rate (j : ℕ) : Cost N (P.length N j) (P.space j) := h.exact _
theorem energy_pos (j : ℕ) : 0 < P.energy N j := h.positive _
theorem weight_pos (j : ℕ) : 0 < P.weight N j := h.positive _
theorem length_one (j : ℕ) : 1 ≤ P.length N j := h.unit (by omega)
theorem positive_radius (j : ℕ) : 0 < P.radius N j := by
  have := h.nat
  unfold radius; positivity

theorem time_enough (j : ℕ) :
    8*((N:ℝ)*P.radius N j) ≤ P.length N j := by
  apply ((h.fixed (a := 8) (by norm_num) (by norm_num)).mul
    (h.self.mul (P.box_rate h j))).weaken
  unfold box space; omega

theorem previous (j : ℕ) : P.length N j ≤ P.radius N (j+1) := by
  rw [radius,nat_power]
  apply (P.length_rate h j).weaken
  unfold box space; rw [depth_next]; omega

theorem separate (j : ℕ) : 8*P.energy N (j+1) ≤ P.energy N j := by
  apply h.conquer _ (by norm_num) (by norm_num)
  rw [cutoff_next]; have := P.hop_large; omega

omit h in
theorem enough (hj : j ≤ P.last+1) :
    8*(P.box j:ℤ) ≤ P.m := by
  have := P.length_le hj
  unfold space at this
  unfold box; omega

theorem moment (hj : j ≤ P.last+1) :
    ((N:ℝ)*P.radius N j)^(P.m+8) ≤ (P.length N j)^P.m := by
  apply (h.self.mul (P.box_rate h j)).slack
  · unfold box space; omega
  exact_mod_cast P.length_le hj

theorem cost_base (j : ℕ) :
    P.radius N j ≤ ((↑(N^(ballast j)):ℝ)^8/P.energy N j) := by
  rw [nat_power,← Base.times,energy,← h.sub]
  apply (P.box_rate h j).weaken
  unfold box ballast cutoff; omega

theorem pace_step (hj : j ≤ P.last) (hc : ∀ k ≤ l, allowances k P.m N) :
    SpaceStep l P.m (P.length N j) (P.energy N j) (P.energy N (j+1))
      (power N P.hop) N (P.radius N (j+1)) := by
  have hb := (((h.fixed (a := 3) (by norm_num) (by norm_num)).mul
    (h.exact P.hop)).mul h.self).mul (P.length_rate h j)
  have hl : 1+↑P.hop+1+↑(P.space j)+1 ≤ (↑(P.box (j+1)):ℤ) := by
    unfold box space
    rw [depth_next]
    omega
  have hh := P.hop_large
  refine ⟨P.m_large,zero_le_one.trans (P.length_one h j),(P.energy_pos h _).le,P.energy_pos h _,
    h.unit (by omega),?_,hc,?_,?_,?_⟩
  · rw [energy,energy,← h.add,cutoff_next]
    exact h.mono (by omega)
  · rw [← Nat.cast_pow,nat_power]
    apply h.conquer _ (by norm_num) (by norm_num)
    have hd : P.hop ≤ P.R := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold m; omega
  · rw [radius,nat_power]
    exact hb.weaken (by omega)
  rw [radius,nat_power]
  exact hb.slack hl (P.enough (by omega))

theorem tail (hj : j ≤ P.last+1) (hc : ∀ k ≤ l, allowances k P.m N)
    (hn : n+P.m+8 ≤ l) : TailStep n P.m (P.radius N j) N (P.length N j) := by
  have hv := P.time_enough h j
  exact ⟨P.positive_radius h _,h.one,(hc _ hn).2.2.2.2.1,(hc n (by omega)).2.1,
    (hc n (by omega)).2.2.2.2.2,by linarith [show 0 ≤ (N:ℝ)*P.radius N j by positivity],
    P.moment h hj⟩

end Plan

end Schedule
end Kitaev
