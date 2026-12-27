module

public import Chiral.PlanPowers
public import Chiral.PlanTime
public import Chiral.PowerLift

/-!
# Margins for convolution, clipping and the two-cone expansion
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

theorem energy_tiny (j : ℕ) : P.energy N j ≤ 1/2000000 := by
  simpa only [Nat.cast_ofNat,energy,source] using (h.exact (P.cutoff j)).small
    (by unfold cutoff; omega) (by decide : 0 < 2000000) (h.large_enough _ (by norm_num))

theorem energy_range (hj : j ≤ P.last+1) :
    0 < P.energy N j ∧ P.energy N j ≤ 1 ∧ 1 ≤ (N:ℝ)^P.D*P.energy N j := by
  apply h.rate (by unfold cutoff; omega)
  have := P.depth_le hj
  unfold cutoff D; omega

theorem tiny_tail (hj : j ≤ P.last+1) : 1/(N:ℝ)^P.D ≤ (P.energy N j)^3 := by
  rw [energy,← Base.times,one_div,← Nat.cast_pow,nat_power,power,← _root_.zpow_neg]
  apply h.mono
  have := P.depth_le hj
  unfold cutoff D; omega

theorem lift_radius (j : ℕ) :
    64*((N:ℝ)^2/P.energy N j) ≤ P.radius N j := by
  rw [radius,nat_power]
  apply ((h.fixed (a := 64) (by norm_num) (by norm_num)).mul
    ((h.self.pow 2).div (P.cutoff j))).weaken
  unfold box cutoff; omega

theorem wide_rate {u : ℤ} (ha : Cost N a u) : Cost N (wide N a) (u+2) := by
  exact ((h.fixed (a := 3) (by norm_num) (by norm_num)).mul (h.self.mul ha)).up (by omega)

theorem next_small (hj : j ≤ P.last+1) :
    wide N (P.length N j) * (8*P.energy N (j+1)) ≤ 1/80 := by
  have he := (h.fixed (a := 8) (by norm_num) (by norm_num)).mul (h.exact (P.cutoff (j+1)))
  have hb := (wide_rate h (P.length_rate h j)).mul he
  have hh := P.tax_small
  have hu : (P.space j:ℤ)+2+(1+P.cutoff (j+1)) ≤ -1 := by
      unfold space cutoff
      rw [depth_next]
      unfold tax at hh
      omega
  simpa only [Nat.cast_ofNat,energy,source] using hb.small hu (by decide : 0 < 80) (h.large_enough _ (by norm_num))

theorem source_small (j : ℕ) :
    wide N ((N:ℝ)^2) * (8*P.energy N (j+1)+P.source N) ≤ 1/80 := by
  have he := (h.fixed (a := 8) (by norm_num) (by norm_num)).mul (h.exact (P.cutoff (j+1)))
  have hb := (wide_rate h (h.self.pow 2)).mul (he.add (h.exact (100-2*(P.A:ℤ))))
  have hh := P.hop_large
  have hg := P.strong
  have hu : P.cutoff (j+1) ≤ -(P.hop:ℤ) := by unfold cutoff; rw [depth_next]; omega
  simpa only [Nat.cast_ofNat,energy,source] using hb.small (by omega)
    (by decide : 0 < 80) (h.large_enough _ (by norm_num))

end Plan

end Schedule
end Kitaev
