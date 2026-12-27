module

public import Chiral.BoundaryPhase

/-!
# The microscopic mass lies strictly between asymptotic regimes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

variable {ε : ℝ → ℝ} {s j : ℝ}

theorem Branches.size (h : Branches ρ g ε) (hw : Window ρ X) (hx : energyUnit X = 1)
    (hj : |j| = 1) (hs : |s| = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ (branch g ε X t j s).q ∧
      (branch g ε X t j s).q ≤ 16*t := by
  filter_upwards [h X hw hx,self_mem_nhdsWithin] with t ht htt
  obtain ⟨_,hh,hq,_⟩ := ht j s hj hs
  change 0 < t at htt
  exact ⟨by linarith,hq⟩

theorem Branches.weak (h : Branches ρ g ε) (hw : Window ρ X) (hx : energyUnit X = 1)
    (hj : |j| = 1) (hs : |s| = 1) :
    Tendsto (fun t : ℝ => (branch g ε X t j s).q) (𝓝[>] 0) (𝓝[>] 0) := by
  have hb := h.size hw hx hj hs
  have hu := right_limit.const_mul 16
  rw [mul_zero] at hu
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    right_limit hu (hb.mono fun _ hh => hh.1) (hb.mono fun _ hh => hh.2),?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht ht'
  exact lt_of_lt_of_le ht' ht.1

theorem Branches.lower (h : Branches ρ g ε) (he : Control ε) (hw : Window ρ X)
    (hx : energyUnit X = 1) (hj : |j| = 1) (hs : |s| = 1) :
    Tendsto (fun t : ℝ =>
      let Q := branch g ε X t j s
      Q.q^4 / |signedMass g Q|) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ he.above
  · filter_upwards with t
    positivity
  filter_upwards [h.size hw hx hj hs,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  dsimp only
  rw [branch_abs hx ht' hs]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (ht'.le.trans ht.1) ht.2 4)
    (threshold_pos ε (by positivity)).le

/-- These inputs escape every fixed-power hypothesis in the main theorem. -/
theorem Branches.upper (h : Branches ρ g ε) (he : Control ε) (hw : Window ρ X)
    (hx : energyUnit X = 1) (hj : |j| = 1) (hs : |s| = 1)
    (hr : 0 ≤ r) (hr' : r < 4) :
    Tendsto (fun t : ℝ =>
      let Q := branch g ε X t j s
      |signedMass g Q| / Q.q^r) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (he.scaled hr' (by norm_num : (0:ℝ) < 16))
  · filter_upwards [h.size hw hx hj hs,self_mem_nhdsWithin] with t ht ht'
    exact div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (lt_of_lt_of_le ht' ht.1) r).le
  filter_upwards [h.size hw hx hj hs,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  dsimp only
  rw [branch_abs hx ht' hs]
  exact div_le_div_of_nonneg_left (threshold_pos ε (by positivity)).le
    (Real.rpow_pos_of_pos ht' _) (Real.rpow_le_rpow ht'.le ht.1 hr)

end Claim.Boundary
end Kitaev
