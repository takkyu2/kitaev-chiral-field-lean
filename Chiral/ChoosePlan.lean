module

public import Chiral.PowerPlan

/-!
# Selection of a finite iteration for every admissible real error exponent
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft
open scoped MatrixOrder

open Topology
variable {N n l j k m : ℕ} {a b c d x y κ u v w : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H R : Obs L} {V X Y : Cell L → Obs L}
variable {D : Frame (Space L)} {s : Cell L → ℝ}
variable {r τ η z q : ℝ}

/-- The loss between the perturbation exponent and its fourth-order limit
pays for both the shell widths and the integer roundings. -/
theorem choose_plan (hr : 3 ≤ r) (ht : 0 < τ) (he : τ < 4/r-1) :
    ∃ P : Plan, (P.A:ℝ) < P.R/r ∧ τ*P.R ≤ P.T := by
  have hr₀ : 0 < r := by linarith
  let e := 4/r-1-τ
  have he₀ : 0 < e := by unfold e; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (26/e)
  let b := 20000 + (n+2) * (200*(n+2))
  let w := (n+1)*b
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (by unfold b; omega : 1 ≤ b)
  have hw : (0:ℝ) < w := by
    change (0:ℝ) < ↑((n+1)*b)
    push_cast
    have := zero_lt_one.trans_le hb
    positivity
  let T := ⌈τ*w⌉₊
  have hT : τ*w ≤ T := Nat.le_ceil _
  have ht₁ : 1 ≤ T := Nat.ceil_pos.mpr (mul_pos ht hw)
  have hT' : (T:ℝ) < τ*w+1 := Nat.ceil_lt_add_one (mul_pos ht hw).le
  let A := (w+20*b+T+3)/4
  have ha : w+20*b+T ≤ 4*A := by unfold A; omega
  have ha' : 4*(A:ℝ) ≤ w+20*(b:ℝ)+T+3 := by
    exact_mod_cast (by unfold A; omega : 4*A ≤ w+20*b+T+3)
  have hbudget : 20*(b:ℝ)+4 < e*w := by
    have h₁ := (div_lt_iff₀ he₀).mp hn
    have h₂ := mul_lt_mul_of_pos_right h₁ (zero_lt_one.trans_le hb)
    change 20*(b:ℝ)+4 < e*(↑((n+1)*b):ℝ)
    push_cast
    linarith only [h₂,hb,mul_pos he₀ (zero_lt_one.trans_le hb)]
  have hcut : (A:ℝ) < w/r := by
    unfold e at hbudget
    rw [show (w:ℝ)/r = 4/r*w/4 by ring]
    linarith only [ha',hT',hbudget]
  have h₃ : 3*A ≤ w := by
    have hr₁ := (lt_div_iff₀ hr₀).mp hcut
    have h₃' : 3*(A:ℝ) ≤ w := by
      linarith only [hr₁,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)]
    exact_mod_cast h₃'
  exact ⟨⟨n,b,A,T,ht₁,le_rfl,h₃,ha⟩,hcut,hT⟩

theorem Plan.R_pos (P : Plan) : (0:ℝ) < P.R := by
  have hb : 0 < P.hop := by have := P.hop_large; omega
  exact_mod_cast (Nat.mul_pos (Nat.succ_pos P.last) hb)

end Schedule
end Kitaev
