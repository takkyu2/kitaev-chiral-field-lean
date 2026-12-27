module

public import Chiral.Census
public import Chiral.Penalty

/-!
# Finite-volume vacuum comparison with boundary twists and a mass term
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Patch
open Matter FluxBound Bloch

variable {L : ℕ} [NeZero L]


open Grid Real

variable {x y κ : ℝ} {z w : ℂ} {p k K : ℕ} {u v : Cell L → Bool}

def vac (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) :=
  energy x y κ (z • signedShift ex u) (w • signedShift ey v)

def diff (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) (c : Point L) :=
  siteValue x y κ 1 1 u v c - siteValue x y κ 1 1 (blank L) (blank L) c -
    (siteValue x y 0 z w u v c - siteValue x y 0 z w (blank L) (blank L) c)

def patchCost := 32 * diracCost
def nearCost (κ : ℝ) (K : ℕ) := 2 * √(84*|κ|) + 32/(2:ℝ)^K

theorem near_cost_nn (κ : ℝ) (K : ℕ) : 0 ≤ nearCost κ K := by unfold nearCost; positivity

theorem patch_cost_pos : 0 < patchCost := by unfold patchCost diracCost; positivity

theorem far_bound (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hL : 2*radius k < L) (c : Point L)
    (hc : Clean u v (cell c) (radius k)) :
    |diff x y κ z w u v c| ≤ decay patchCost k := by
  have ha := far_twist hx hy hk norm_one norm_one hL c hc
  have hb := far_twist hx hy (by norm_num : |(0:ℝ)| ≤ 1) hz hw hL c hc
  refine le_trans (abs_sub _ _) (le_trans (add_le_add ha hb) (le_of_eq ?_))
  unfold decay patchCost
  ring

theorem near_bound (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hL : 2*radius K < L)
    (u v : Cell L → Bool) (c : Point L) :
    |diff x y κ z w u v c| ≤ nearCost κ K := by
  have h (a b : Cell L → Bool) : |siteValue x y κ 1 1 a b c - siteValue x y 0 z w a b c| ≤
      √(84*|κ|) + 16/(2:ℝ)^K := by
    apply le_trans (abs_sub_le _ (siteValue x y 0 1 1 a b c) _)
    apply add_le_add _ (near_twist hx hy (by norm_num) hz hw hL a b c)
    simpa only [siteValue,one_smul] using mass_distance hx hy hk (shift_unit ex a) (shift_unit ey b) c
  rw [diff,sub_sub_sub_comm]
  exact le_trans (abs_sub _ _) (le_trans (add_le_add (h u v) (h _ _))
    (le_of_eq (by unfold nearCost; ring)))

theorem sum_site (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) :
    ∑ c, siteValue x y κ z w u v c = -2 * vac x y κ z w u v := by
  unfold siteValue vac energy
  rw [← tr_eq]
  ring

theorem sum_diff (x y κ : ℝ) (z w : ℂ) (u v : Cell L → Bool) :
    ∑ c, diff x y κ z w u v c = -2 * (vac x y κ 1 1 u v -
      vac x y κ 1 1 (blank L) (blank L) - (vac x y 0 z w u v -
        vac x y 0 z w (blank L) (blank L))) := by
  simp only [diff,Finset.sum_sub_distrib,sum_site]
  ring

def errorBudget (κ : ℝ) (p K L F : ℕ) :=
  (2*(L:ℝ)^2*decay patchCost K +
    (tailCost patchCost p + nearCost κ K * (2*(2*(radius p:ℝ))^2)) * F) / 2

theorem relative_error (hx : Near x) (hy : Near y) (hk : |κ| ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hL : 2*radius K < L) (hp : p ≤ K)
    (u v : Cell L → Bool) :
    |vac x y κ 1 1 u v - vac x y κ 1 1 (blank L) (blank L) -
      (vac x y 0 z w u v - vac x y 0 z w (blank L) (blank L))| ≤
        errorBudget κ p K L (negativeFaces u v) := by
  have h (k : ℕ) (hle : k ≤ K) : 2*radius k < L := by
    refine lt_of_le_of_lt ?_ hL
    unfold radius
    gcongr
  have he := sum_bound (near_cost_nn κ K) patch_cost_pos.le hp
    (near_bound hx hy hk hz hw hL u v)
    (u := u) (v := v) (fun k hle c hc => far_bound hx hy hk hz hw (h k hle) c hc)
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans he
  rw [sum_diff,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  unfold errorBudget
  linarith only [hh]

end Patch
end Kitaev
