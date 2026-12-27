module

public import Chiral.BoundaryBias

/-!
# Two chiral phases closer to cancellation than every fixed power below four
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

/-- The two signs and either sign of J work on the same interval.
Neither the gap nor the choice of sign is an input. -/
def Branches (ρ : ℝ) (g : Triple → ℝ) (ε : ℝ → ℝ) : Prop :=
  ∀ X, Window ρ X → energyUnit X = 1 →
  ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j s : ℝ, |j| = 1 → |s| = 1 →
    let Q := branch g ε X t j s
    let B := threshold ε (16*t)
    0 < Q.κ ∧ 13*t ≤ Q.q ∧ Q.q ≤ 16*t ∧ signedMass g Q = s*B ∧
      Phase Q (4*nodeFactor X*B) (ε (16*t)) s ∧
      ∀ᶠ n in atTop, 0 < s*contrast Q n ∧
        |fourthGap Q n / |contrast Q n| - 1| ≤ ε (16*t)

theorem Applies.branches (ha : Applies ρ g ε) (he : Control ε) (hc : Calibration ρ g)
    (hu : ∀ X, Window ρ X → |g X| ≤ 630)
    (ho : ∀ {Q : Input} {M e x y f : ℝ}, Phase Q M e x → 0 < y*x → e ≤ f → Phase Q M f y) :
    Branches ρ g ε := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  change 0 < δ at hδ
  intro X hw hx
  have hl : Tendsto (fun t : ℝ => 16*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_limit.const_mul 16
  filter_upwards [self_mem_nhdsWithin,he.small,hl.eventually_lt_const hδ,
    hl.eventually_lt_const zero_lt_one] with t ht hB hδ' ht'
  intro j s hj hs
  let Q := branch g ε X t j s
  have hn : 0 < 16*t := mul_pos (by norm_num) ht
  obtain ⟨hκ,hq,hq'⟩ := branch_q (phase_window hw hc) (hu X hw) hx ht hB hj hs
  have hq₀ : 0 < Q.q := (mul_pos (by norm_num : (0:ℝ) < 13) ht).trans_le hq
  have hr : Readout Q g (threshold ε Q.q) (ε Q.q) :=
    h (show Q.q ∈ Set.Ioo 0 δ from ⟨hq₀,hq'.trans_lt hδ'⟩)
      Q (show 0 < energyUnit X by rw [hx]; norm_num) (by rw [show Q.axes = X from example_axes hx]; exact hw) rfl
  have hv : 0 < threshold ε (16*t) := threshold_pos _ hn
  have hm : threshold ε Q.q ≤ |signedMass g Q| :=
    (he.ordered hq₀ hq' ht'.le).trans_eq (branch_abs hx ht hs).symm
  have hd : ε Q.q ≤ ε (16*t) := he.mono hq₀ hn hq'
  obtain ⟨hp,hp'⟩ := hr.2 (.inl hm)
  refine ⟨hκ,hq,hq',branch_mass hx,?_,?_⟩
  · have hg : 0 < s*signedMass g Q := by
      unfold Q
      rw [branch_mass hx,← mul_assoc,← sq,← sq_abs,hs]
      simpa using hv
    rw [← branch_leading (g := g) (ε := ε) (j := j) hx ht hs]
    exact ho hp hg hd
  filter_upwards [hp'] with n hn'
  refine ⟨?_,hn'.2.trans hd⟩
  have hs' := hn'.1
  unfold Q at hs'
  rw [branch_mass hx,← mul_assoc,mul_comm (contrast _ _)] at hs'
  exact pos_of_mul_pos_left hs' hv.le

end Claim.Boundary
end Kitaev
