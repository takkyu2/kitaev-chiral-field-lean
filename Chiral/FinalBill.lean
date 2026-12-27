module

public import Chiral.FinalPlan

/-!
# Relative and absolute errors at the terminal scale
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {L N n l j k : ℕ}

variable (P : Plan) (h : Base N)

open FinalStep

namespace Plan

def accuracy (N : ℕ) := 8*(((P.last:ℝ)+2)*P.b N)

include h

theorem final_weak :
    (P.B N:ℝ)^2*((N:ℝ)*(2*P.weight N P.last)/P.g N) ≤ 1 := by
  have h₁ := h.self.mul ((h.fixed (a := 2) (by norm_num) (by norm_num)).mul (h.exact (P.total P.last)))
  have h₂ := (h.exponent (P.space (P.last+1)+5)).pow 2
  apply (h₂.mul (h₁.div (P.cutoff (P.last+1)))).unit
  have hh := P.terminal
  have hm := P.tax_small
  unfold tax at hm
  unfold cutoff at hh
  unfold space cutoff
  omega

theorem final_speed :
    (P.radius N (P.last+1):ℝ)^2*((N:ℝ)*(2*P.weight N P.last)) ≤ P.g N := by
  have hh := P.final_block h
  have hw := P.weight_pos h P.last
  apply le_trans _ ((div_le_one (P.gpos h)).mp (show
    (P.B N:ℝ)^2*((N:ℝ)*(2*P.weight N P.last))/P.g N ≤ 1 by
      rw [mul_div_assoc]; exact P.final_weak h))
  gcongr

theorem final_loss : lossFactor (4*P.size N) (P.g N) (P.lossBase N) ≤ P.b N := by
  have ht := h.fixed (a := 2) (by norm_num) (by norm_num)
  have h₀ := h.self.mul (h.self.mul (ht.mul (h.exact (P.total P.last))))
  have h₁ := (h.fixed (a := 4) (by norm_num) (by norm_num)).mul h₀
  have h₂ := ((h.fixed (a := 10^12) (by norm_num) (by norm_num)).mul h₁).mul
    ((h.exponent (ballast (P.last+3))).pow 22)
  apply (ht.mul (h₂.div_pow (P.cutoff (P.last+1)) 3)).weaken
  have hh := P.terminal
  have hm := P.tax_small
  unfold tax at hm
  unfold ballast
  omega

theorem accuracy_small (hn : 32*((P.last:ℝ)+2) ≤ N) : P.accuracy N ≤ 1/4 := by
  have hv := P.target
  have hh : Cost N (32*((P.last:ℝ)+2)) 1 := ⟨h,by positivity,hn.trans h.self.le⟩
  unfold accuracy b
  linarith only [(hh.mul (h.exact (-(P.T:ℤ)))).unit (by omega)]

theorem final_fees (hn : 32*((P.last:ℝ)+2) ≤ N) :
    0 ≤ P.price N P.last ∧ P.price N P.last + P.b N ≤ 1/8 ∧ 2*P.c N ≤ P.g N := by
  have hb := P.bpos h
  have hg := P.gpos h
  have hu := P.accuracy_small h hn
  unfold accuracy at hu
  change 0 ≤ ((P.last:ℝ)+1)*P.b N ∧ ((P.last:ℝ)+1)*P.b N+P.b N ≤ 1/8 ∧ _
  have hs : 2*P.b N ≤ 1 := by nlinarith only [hu,hb,mul_nonneg (Nat.cast_nonneg P.last) hb.le]
  exact ⟨by positivity,by linarith only [hu],by unfold c; nlinarith only [mul_le_mul_of_nonneg_right hs hg.le]⟩

end Plan

end Schedule
end Kitaev
