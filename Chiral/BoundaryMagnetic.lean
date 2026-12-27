module

public import Chiral.BoundaryReadout
public import Chiral.BoundaryAllowance

/-!
# Uniform magnetic theorem with increasing relative Heisenberg strength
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

theorem magnetic_size (hk : 0 < Q.energy) (ht : 0 < Q.amp) (hκ : Q.κ = 0)
    (hj : |Q.J| ≤ Q.energy*b) (hb : Q.amp ≤ b) :
    0 < Q.q ∧ Q.q ≤ 2*b := by
  have hv : 0 < b := ht.trans_le hb
  have hh : Q.amp*Q.energy = magSize Q.h := div_mul_cancel₀ _ hk.ne'
  unfold Input.q
  constructor
  · exact ht.trans_le ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg Q.J)) hk.le).trans (le_max_left _ _))
  refine max_le ?_ ?_
  · rw [div_le_iff₀ hk]
    linarith only [hh,hj,mul_le_mul_of_nonneg_right hb hk.le]
  rw [hκ,abs_zero,zero_div,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)]
  positivity

/-- An exchange bound larger than every fixed multiple of every power with
exponent above 3/4. The error tends to zero uniformly in the direction sector. -/
def MagneticRange (ρ : ℝ) (g : Triple → ℝ) (ε : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → Q.κ = 0 → Q.amp = t →
    β*t^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ Q.energy*exchangeLimit ε t →
      Phase Q (magneticMass g Q) (ε (exchangeScale t)) (Coupled.product Q.h)

theorem Applies.magnetic (ha : Applies ρ g ε) (he : Control ε)
    (hu : ∀ Q : Input, 0 < Q.energy → Window ρ Q.axes → Q.κ = 0 →
      |Coupled.product Q.field| ≤ |signedMass g Q|)
    (hm : ∀ {Q : Input} {e f : ℝ}, 0 < Q.energy → Window ρ Q.axes → Q.κ = 0 →
      Phase Q (mixedMass g Q) e (signedMass g Q) → e ≤ f →
      Phase Q (magneticMass g Q) f (Coupled.product Q.h)) :
    MagneticRange ρ g ε := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  change 0 < δ at hδ
  intro β hβ
  have hlim : Tendsto exchangeScale (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_iff.mp scale_small |>.1
  filter_upwards [self_mem_nhdsWithin,right_limit.eventually_lt_const zero_lt_one,
    hlim.eventually_lt_const zero_lt_one,hlim.eventually_lt_const hδ,
    he.exchange_error.eventually_lt_const (by norm_num : (0:ℝ) < 1/3),
    he.exchange_error.eventually_lt_const (by positivity : 0 < β/16),
    scale_small.eventually he.slack] with t ht ht' hx hd hu₀ hβ' hs
  intro Q hk hw hκ ht₀ hp hj
  subst t
  obtain ⟨hb,hb'⟩ := exchange_bounds ht ht'.le hu₀.le hs
  obtain ⟨hq,hq'⟩ := magnetic_size hk ht hκ hj hb
  have hq₀ := hq'.trans hb'
  have hh : threshold ε Q.q ≤ |signedMass g Q| :=
    (he.accepts ht hx.le hs (by linarith only [hβ']) hq hq' hq₀).trans
      (hp.trans (hu Q hk hw hκ))
  have hr : Readout Q g (threshold ε Q.q) (ε Q.q) :=
    h (show Q.q ∈ Set.Ioo 0 δ from ⟨hq,hq₀.trans_lt hd⟩) Q hk hw rfl
  exact hm hk hw hκ (hr.2 (.inl hh)).1 (he.mono hq (scale_pos ht) hq₀)

end Claim.Boundary
end Kitaev
