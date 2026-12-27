module

public import Chiral.ExchangeSaturation
public import Chiral.Identification

/-!
# Ordered limits on the two microscopic families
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

/-- The even side goes to infinity at each fixed positive t. -/
theorem tends_one {a : ℝ → ℕ → ℝ} {b : ℝ → ℝ}
    (he : Tendsto b (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, |a t n - 1| ≤ b t) :
    Tendsto (fun p : ℝ × ℕ => a p.1 p.2) ordered (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  apply eventually_curry_iff.mpr
  filter_upwards [he.eventually_lt_const hδ,h] with t ht hh
  filter_upwards [hh] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt ht

/-- The same limit follows using either the model coefficient or a pair of
biased spin gaps measured at exactly the same finite size. -/
theorem Branches.gap (h : Branches ρ g ε) (he : Control ε) (hw : Window ρ X)
    (hx : energyUnit X = 1) (hj : |j| = 1) (hs : |s| = 1) :
    Tendsto (fun p : ℝ × ℕ =>
      fourthGap (branch g ε X p.1 j s) p.2 / (4*nodeFactor X*threshold ε (16*p.1)))
      ordered (𝓝 1) ∧
    Tendsto (fun p : ℝ × ℕ =>
      let Q := branch g ε X p.1 j s
      fourthGap Q p.2 / |contrast Q p.2|) ordered (𝓝 1) := by
  have hl := he.zero.comp (scale_right (by norm_num : (0:ℝ) < 16))
  constructor
  · apply tends_one (a := fun t n =>
      fourthGap (branch g ε X t j s) n / (4*nodeFactor X*threshold ε (16*t))) hl
    filter_upwards [h X hw hx] with t ht
    obtain ⟨_,_,_,_,hp,_⟩ := ht j s hj hs
    exact hp.1.estimate
  apply tends_one (a := fun t n =>
    fourthGap (branch g ε X t j s) n / |contrast (branch g ε X t j s) n|) hl
  filter_upwards [h X hw hx] with t ht
  obtain ⟨_,_,_,_,_,hc⟩ := ht j s hj hs
  exact hc.mono fun _ hn => hn.2

theorem MagneticRange.ray_gap (h : MagneticRange ρ g ε) (he : Control ε)
    (hw : Window ρ X) (hx : energyUnit X = 1) (hj : |j| = 1) (hs : |s| = 1) :
    Tendsto (fun p : ℝ × ℕ =>
      fourthGap (ray ε X p.1 j s) p.2 / (24*nodeFactor X*g X*p.1^3)) ordered (𝓝 1) := by
  have hl := he.exchange_error.comp (scale_right (by norm_num : (0:ℝ) < 6))
  apply tends_one (a := fun t n =>
    fourthGap (ray ε X t j s) n / (24*nodeFactor X*g X*t^3)) hl
  filter_upwards [h.ray_phase hw hx] with t ht
  exact (ht j s hj hs).2.2.2.1.estimate

end Claim.Boundary
end Kitaev
