module

public import Chiral.SegmentReady
public import Chiral.PlanBill

/-!
# Length and propagation estimates at fixed mass during the final interpolation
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

def g (N : ℕ) := P.energy N (P.last+1)
def b (N : ℕ) := power N (-(P.T:ℤ))
def c (N : ℕ) := P.b N * P.g N
def B (N : ℕ) := N^(P.space (P.last+1)+5)
def v (N : ℕ) := power N (P.space (P.last+1)+7)
def size (N : ℕ) := (N:ℝ)*((N:ℝ)*(2*P.weight N P.last))
def lossBase (N : ℕ) := N^ballast (P.last+3)
def orderOut := 3*P.m+80

theorem last_power : 8*((P.space (P.last+1):ℤ)+7) ≤ P.m := by
  have := P.depth_le (le_refl _)
  unfold space m
  omega

include h

theorem gpos : 0 < P.g N := P.energy_pos h _
theorem bpos : 0 < P.b N := h.positive _
theorem cpos : 0 < P.c N := mul_pos (P.bpos h) (P.gpos h)
theorem vone : 1 ≤ P.v N := h.unit (by omega)
theorem size_pos : 0 < P.size N := by
  have := P.weight_pos h P.last
  have := h.pos
  unfold size; positivity

theorem final_block : (P.radius N (P.last+1):ℝ) ≤ P.B N := by
  rw [B,nat_power]
  apply (P.box_rate h _).weaken
  unfold box space; omega

theorem final_v : P.v N ≤ (P.lossBase N:ℝ)^8/P.g N := by
  rw [lossBase,nat_power,← Base.times,g,energy,← h.sub]
  apply h.mono
  unfold space cutoff ballast
  omega

theorem final_pace (hc : ∀ j ≤ P.orderOut, allowances j P.m N) :
    SpaceStep (lastOrder P.m) P.m (P.length N (P.last+1)) (P.g N) (P.g N) 1 N (P.B N) := by
  have hh := P.last_power
  have hm := P.m_large
  have hu := ((h.fixed (a := 3*1) (by norm_num) (by norm_num)).mul h.self).mul
    (P.length_rate h (P.last+1))
  refine ⟨hm,zero_le_one.trans (P.length_one h _),(P.gpos h).le,P.gpos h,le_rfl,by simp,
    fun j hj => hc j (by unfold lastOrder order at hj; unfold orderOut; omega),?_,?_,?_⟩
  · rw [mul_one,← Nat.cast_pow,nat_power]
    exact (h.fixed (by norm_num) (by norm_num)).weaken (by omega)
  · rw [B,nat_power]
    exact hu.weaken (by omega)
  rw [B,nat_power]
  exact hu.slack (by omega) (by omega)

theorem final_tail (hc : ∀ j ≤ P.orderOut, allowances j P.m N) :
    TailStep 12 P.m (P.B N) N (P.v N) := by
  have hh := P.last_power
  have hp := h.nat
  have hv := h.self.mul (h.exponent (P.space (P.last+1)+5))
  have hu : 12+P.m+8 ≤ P.orderOut := by unfold orderOut; omega
  exact ⟨by unfold B; positivity,h.one,(hc _ hu).2.2.2.2.1,(hc 12 (by omega)).2.1,
    (hc 12 (by omega)).2.2.2.2.2,hv.weaken (by omega),hv.slack (by omega) hh⟩

end Plan

end Schedule
end Kitaev
