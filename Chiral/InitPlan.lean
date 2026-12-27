module

public import Chiral.PlanWindow

/-!
# Propagation from the solvable spin model to the first cutoff
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

theorem NearModel.start (h : NearModel x y κ) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hh : watchPrice n ≤ c) :
    Timed (exactH L x y κ) n c 32 := by
  apply start_spin hL _ _ _ _ _ hn hc hh
  obtain ⟨hx,hx'⟩ := h.hx
  obtain ⟨hy,hy'⟩ := h.hy
  simp [Propagation.strength,exchange,Axis,Fin.sum_univ_three,
    abs_of_nonneg (show 0 ≤ x by linarith),abs_of_nonneg (show 0 ≤ y by linarith)]
  linarith [h.small.trans (Patch.maxMass_le _)]

namespace Plan
variable (P) (h : Base N)
def initial (N : ℕ) := power N (100-(P.A:ℤ))

include h

theorem start_step (hc : ∀ k ≤ l, allowances k P.m N) :
    SpaceStep l P.m N 32 (P.energy N 0) (power N 2) N (P.radius N 0) := by
  have ht := (((h.fixed (a := 3) (by norm_num) (by norm_num)).mul (h.exact 2)).mul h.self).mul h.self
  refine ⟨P.m_large,h.pos.le,by norm_num,P.energy_pos h _,h.unit (by decide),?_,hc,?_,?_,?_⟩
  · rw [energy,← h.add,show 2+P.cutoff 0 = 1 by simp [cutoff,depth],power,zpow_one]
    linarith only [h.large]
  · rw [← Nat.cast_pow,nat_power]
    exact h.conquer (by have := P.m_large; omega) (by norm_num) (by norm_num)
  · rw [radius,nat_power]
    exact ht.weaken (by simp [box,depth])
  rw [radius,nat_power]
  exact ht.slack (by simp [box,depth]) (P.enough (by omega))

theorem initial_speed :
    (P.radius N 0:ℝ)^2*(N*P.initial N) ≤ P.energy N 0 := by
  apply (((P.box_rate h 0).pow 2).mul (h.self.mul (h.exact (100-(P.A:ℤ))))).weaken
  have := P.strong
  have := P.hop_large
  simp only [box,depth,cutoff,zero_mul]
  omega

theorem initial_relative :
    lossFactor (2*P.initial N) (P.energy N 0) (N^ballast 0) ≤ P.price N 0 := by
  have ht := h.fixed (a := 2) (by norm_num) (by norm_num)
  have hh := ht.mul (h.exact (100-(P.A:ℤ)))
  have he := ((h.fixed (a := 10^12) (by norm_num) (by norm_num)).mul hh).mul
    ((h.exponent (ballast 0)).pow 22)
  rw [price,Nat.cast_zero,zero_add,one_mul]
  apply (ht.mul (he.div_pow (P.cutoff 0) 3)).weaken
  have := P.strong
  have := P.hop_large
  simp only [ballast,depth,cutoff,zero_mul,mul_zero]
  omega

theorem initial_fits : 2*P.source N+P.gapError N ≤ P.weight N 0 ∧ P.gapError N ≤ P.rest N 0 := by
  have hh := h.fixed (a := 2) (by norm_num) (by norm_num)
  have h₁ : P.linear 0 ≤ P.total 0 := le_max_left _ _
  have hp := P.hop_large
  constructor
  · apply ((hh.mul (h.exact (100-2*(P.A:ℤ)))).add (h.exact (100-4*(P.A:ℤ)))).weaken
    simp only [linear,cutoff,depth,zero_mul] at h₁
    omega
  apply h.mono
  simp only [error,cutoff,depth,zero_mul]
  omega

theorem initial_radius : (N:ℝ)^2 ≤ P.radius N 0 ∧ (N:ℝ)^2 ≤ P.length N 0 := by
  rw [radius,nat_power]
  exact ⟨(h.self.pow 2).weaken (by simp [box,depth]),(h.self.pow 2).weaken (by simp [space,depth])⟩

end Plan

end Schedule
end Kitaev
