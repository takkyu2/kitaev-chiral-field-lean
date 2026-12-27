module

public import Chiral.ExchangeRays

/-!
# An explicit family with exchange larger than every fixed power above 3/4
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

theorem MagneticRange.ray_phase (h : MagneticRange ρ g ε)
    (hw : Window ρ X) (hx : energyUnit X = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j s : ℝ, |j| = 1 → |s| = 1 →
      let Q := ray ε X t j s
      Q.κ = 0 ∧ Q.amp = 6*t ∧ |Q.J| = exchangeLimit ε Q.amp ∧
        Phase Q (24*nodeFactor X*g X*t^3) (ε (exchangeScale (6*t))) (6*s*t^3) := by
  have he := (scale_right (by norm_num : (0:ℝ) < 6)).eventually (h (1/36) (by norm_num))
  filter_upwards [self_mem_nhdsWithin,he] with t ht hu
  intro j s hj hs
  let Q := ray ε X t j s
  have hk : Q.energy = 1 := hx
  have hm : Q.amp = 6*t := ray_amp hx ht hs
  have ha : |Q.J| = exchangeLimit ε (6*t) := ray_exchange ht hj
  have hp := hu Q (by rw [hk]; norm_num) (by rw [show Q.axes = X from ray_axes hx]; exact hw)
    rfl hm (ray_field hx ht hs).symm.le (by rw [hk,ha,one_mul])
  refine ⟨rfl,hm,?_,?_⟩
  · exact ha.trans (congrArg (exchangeLimit ε) hm.symm)
  unfold Q at hp
  rwa [ray_lead hx ht hs,ray_product] at hp

theorem Control.ray_approach (he : Control ε) (X : Triple) (s : ℝ) (hj : |j| = 1)
    (hs : |s| = 1) (hx : energyUnit X = 1) :
    Tendsto (fun t : ℝ =>
      let Q := ray ε X t j s
      |Q.J| / Q.amp ^ ((3:ℝ)/4)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a : ℝ, 3/4 < a → Tendsto (fun t : ℝ =>
      let Q := ray ε X t j s
      Q.amp^a / |Q.J|) (𝓝[>] 0) (𝓝 0) := by
  have ht := scale_right (by norm_num : (0:ℝ) < 6)
  constructor
  · apply (he.three_quarters.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    dsimp only [Function.comp_apply]
    rw [ray_amp hx ht' hs,ray_exchange ht' hj]
  intro a ha
  apply ((he.all_larger ha).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  dsimp only [Function.comp_apply]
  rw [ray_amp hx ht' hs,ray_exchange ht' hj]

end Claim.Boundary
end Kitaev
