module

public import Chiral.RibbonAdjust
public import Chiral.RibbonIsing
public import Chiral.RibbonSpin

/-!
# Operator-norm approximation to both exact band actions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

variable {c : Triad (Space L)}

theorem Action.psi_op (h : Action a c X Y ε) (hc : Basis3 P c) :
    ‖(X-logical c (psi a))*P‖ ≤ 3*ε := by
  obtain ⟨h₀,h₁,h₂⟩ := hc.psi_action a
  apply hc.estimate_op
  exact three_cases a (by rw [h₀]; exact h.sign₀) (by rw [h₁]; exact h.sign₁)
    (by rw [h₂,sub_neg_eq_add]; exact h.sign₂)

theorem Action.exchange_op (h : Action a c X Y ε) (hc : Basis3 P c) :
    ‖(Y-logical c (exchangePair a))*P‖ ≤ 3*ε := by
  obtain ⟨h₀,h₁,h₂⟩ := hc.exchange_action a
  apply hc.estimate_op
  exact three_cases a (by rw [h₀]; exact h.send₀) (by rw [h₁]; exact h.send₁)
    (by rw [h₂,sub_zero]; exact h.send₂)

theorem Action.sigma_op (h : Action a c X Y ε) (hc : Basis3 P c) :
    ‖(root • Y-logical c (sigma a))*P‖ ≤ Real.sqrt 2 * (3*ε) := by
  rw [logical_sigma,← smul_sub,Matrix.smul_mul,norm_smul,root_norm]
  exact mul_le_mul_of_nonneg_left (h.exchange_op hc) (Real.sqrt_nonneg _)

/-- The second observable has the fusion normalization. -/
def Implementation (P : Obs L) (a : Bool) (A B : Obs L) (δ : ℝ) : Prop :=
  ∃ X Y F S : Obs L,
    Supported a 0 (radius L) X ∧ Supported a 0 (radius L) Y ∧
    X.IsHermitian ∧ Y.IsHermitian ∧ ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ Real.sqrt 2 ∧
    Realizes P X F A δ ∧ Realizes P Y S B δ

def costFactor := 6 * (1 + Real.sqrt 2)

theorem costFactor_pos : 0 < costFactor := by unfold costFactor; positivity

theorem StripPair.implements (h : StripPair a c (radius L) ε X Y) (hc : Basis3 P c)
    (hp : IsStarProjection P) (he : 0 ≤ ε) :
    Implementation P a (logical c (psi a)) (logical c (sigma a)) (costFactor*ε) := by
  have hy : (root • Y).IsHermitian := by
    change star (root • Y) = _
    rw [star_smul,root_star,show star Y = Y from h.hermY]
  have hn : ‖root • Y‖ ≤ Real.sqrt 2 := by
    rw [norm_smul,root_norm]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h.normY
  have h₁ := hc.realize hp h.hermX (psi_star a) (h.psi_op hc)
  have h₂ := hc.realize hp hy (sigma_star a) (h.sigma_op hc)
  exact ⟨X,root • Y,_,_,h.stripX,h.stripY.smul _,h.hermX,hy,h.normX,hn,
    ⟨h₁.sa,h₁.acts,h₁.cost.trans (by unfold costFactor; nlinarith [Real.sqrt_nonneg 2])⟩,
    ⟨h₂.sa,h₂.acts,h₂.cost.trans (by unfold costFactor; nlinarith)⟩⟩

end Ribbon
end Kitaev
