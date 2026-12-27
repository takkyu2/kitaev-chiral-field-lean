module

public import Chiral.PowerPlan

/-!
# Exponent comparisons for the two sources of the quadratic error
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

theorem tax_small : P.tax+10000 ≤ P.hop := by
  have hh := P.tax_limit (j := 1) (by omega)
  rw [one_mul] at hh
  omega

theorem moved (hj : j ≤ P.last) :
    P.total j+P.T+5*(P.hop:ℤ) ≤ 3*P.cutoff (j+1) := by
  rw [P.cutoff_next]
  have := P.total_le (j := j) (by omega)
  omega

theorem decline (j : ℕ) : P.total (j+1) ≤ P.total j := by
  have := P.tax_small
  unfold total linear error
  rw [P.cutoff_next,Nat.succ_mul]
  omega

theorem square (hj : j ≤ P.last) :
    2*P.total j + 2*(P.box (j+1):ℤ) + 16 - P.cutoff (j+1) ≤ P.error (j+1)-4 := by
  have h := P.tax_small
  have ha := P.tax_limit (j := j) (by omega)
  have hr := P.room
  have hu := P.depth_le (j := j+1) (by omega)
  have hv := P.cutoff_next j
  have hh : P.tax = 100*(P.last+2) := rfl
  unfold total linear error box
  rw [Nat.succ_mul j P.tax]
  unfold cutoff at *
  omega

theorem left (hj : j ≤ P.last) :
    P.error j + 2*(P.cutoff (j+1)+P.space j+2) + 3 ≤ P.error (j+1)-4 := by
  have hh : P.tax = 100*(P.last+2) := rfl
  unfold error
  rw [Nat.succ_mul j P.tax]
  unfold cutoff space
  omega

theorem speed (hj : j ≤ P.last) :
    2*(P.box (j+1):ℤ) + 4 + P.total j ≤ P.cutoff (j+1) := by
  have hh := P.moved hj
  have ht := P.tax_small
  unfold tax at ht
  unfold box
  unfold cutoff at *
  omega

theorem gain (hj : j ≤ P.last) :
    P.total j + 22*(ballast (j+1):ℤ) + 6 - P.cutoff (j+1)*3 ≤ -(P.T:ℤ) := by
  have hh := P.moved hj
  have ht := P.tax_small
  unfold tax at ht
  unfold ballast
  omega

theorem terminal :
    P.total P.last + P.T + 5*(P.hop:ℤ) ≤ 3*P.cutoff (P.last+1) := P.moved le_rfl

end Plan

end Schedule
end Kitaev
