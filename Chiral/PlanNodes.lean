module

public import Chiral.PlanBill
public import Chiral.PlanLift

/-!
# Fitting both spin representatives into their assigned strengths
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

theorem node_rate {u v : ℤ} (ha : Cost N a u) (hb : Cost N b v) :
    Cost N (nodeScale N a b) (1+2*(v+(u+2))) := by
  exact ((h.fixed (a := 10^36) (by norm_num) (by norm_num)).mul
    ((hb.mul (wide_rate h ha)).pow 2)).up (by omega)

theorem rest_price (hj : j ≤ P.last) (hc : sumCost n+2 ≤ N) :
    (sumCost n+2)*(nodeScale N (P.length N j) (P.energy N (j+1)) * (2*P.rest N j)) ≤
      P.zout N (j+1) := by
  have hu : Cost N (sumCost n+2) 1 := ⟨h,by unfold sumCost; positivity,hc.trans h.self.le⟩
  have ht := node_rate h (P.length_rate h j) (h.exact (P.cutoff (j+1)))
  have hh := (h.fixed (a := 2) (by norm_num) (by norm_num)).mul (h.exact (P.error j))
  apply (hu.mul (ht.mul hh)).weaken
  have := P.left hj
  omega

theorem lead_price (j : ℕ) (hc : sumCost n+2 ≤ N) :
    (sumCost n+2)*nodePrice N ((N:ℝ)^2) (P.energy N j) (P.source N)
      (2*P.source N) (P.gapError N) ≤ P.xout N j := by
  have hu : Cost N (sumCost n+2) 1 := ⟨h,by unfold sumCost; positivity,hc.trans h.self.le⟩
  have ht := node_rate h (h.self.pow 2) (h.exact (P.cutoff j))
  have he := h.exact (100-2*(P.A:ℤ))
  have ha := (h.fixed (a := 2) (by norm_num) (by norm_num)).mul he
  have hf := (h.fixed (a := 8) (by norm_num) (by norm_num)).mul (h.exact (P.cutoff j))
  have hb := ((wide_rate h (h.self.pow 2)).mul (hf.add he)).mul ha
  apply (hu.mul (ht.mul ((h.exact (100-4*(P.A:ℤ))).add hb))).weaken
  have h₁ : P.linear j ≤ P.total j := le_max_left _ _
  have h₂ : P.error j ≤ P.total j := le_max_right _ _
  have hh := P.hop_large
  unfold linear at h₁
  unfold error at h₂
  omega

end Plan

end Schedule
end Kitaev
