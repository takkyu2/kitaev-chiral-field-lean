module

public import Chiral.PlanCosts

/-!
# Closure of all the scalar conditions for a filtered step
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

theorem price_small (hj : j ≤ P.last+1) (hn : 2*((P.last:ℝ)+2) ≤ N) :
    P.price N j ≤ 1/2 := by
  have hv := P.target
  have hw : 2*((j:ℝ)+1) ≤ N := by linarith only [hn,show (j:ℝ) ≤ P.last+1 by exact_mod_cast hj]
  have hh : Cost N (2*((j:ℝ)+1)) 1 := ⟨h,by positivity,hw.trans h.self.le⟩
  unfold price
  linarith only [(hh.mul (h.exact (-(P.T:ℤ)))).unit (by omega)]

theorem bill (hj : j ≤ P.last) (hN : 2*((P.last:ℝ)+2) ≤ N)
    (hc : ∀ k ≤ l, allowances k P.m N) (hn : 6 ≤ n) (hl : n+2*P.m+26 ≤ l) :
    Bill l n P.m (P.radius N (j+1)) (N^ballast (j+1))
      (P.energy N j) (P.length N j) (P.length N j) (P.weight N j) (P.price N j)
      (P.energy N (j+1)) (P.length N (j+1)) (P.length N (j+1)) (P.weight N (j+1))
      (P.price N (j+1)) (power N P.hop) N (P.xout N (j+1)) (P.zout N (j+1)) := by
  refine ⟨hn,hl,P.pace_step h hj hc,P.tail h (by omega) hc (by omega),
    zero_le_one.trans (P.length_one h _),P.previous h _,P.separate h _,
    P.price_small h (by omega) hN,P.time_enough h _,P.speed_bound h hj,
    P.cost_base h _,?_,P.pieces h _,(P.output_bound h hj).1⟩
  apply (add_le_add_right (P.relative_bound h hj) _).trans_eq
  unfold price; push_cast; ring

end Plan

end Schedule
end Kitaev
