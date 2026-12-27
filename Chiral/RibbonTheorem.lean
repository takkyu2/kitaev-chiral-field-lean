module

public import Chiral.RibbonBand

/-!
# Fusion and crossing on spin strips in Theorem I
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths WeakSpin
open scoped MatrixOrder


variable {L : ℕ} [NeZero L] {P X Y V : Obs L} {a : Bool} {δ r : ℝ} {C : ℕ → ℝ}

theorem Realizes.strip_action (h : Realizes P X V Y δ) (hp : IsStarProjection P)
    (hs : Supported a 0 (radius L) X) (hx : X.IsHermitian) (hy : star Y = Y) (hn : ‖X‖ ≤ r)
    (hb : ∀ p : ℕ, δ * ((L:ℝ)+1)^p ≤ C p) : Claim.StripAction P Y a r C := by
  refine ⟨V,X,h.sa,h.acts,?_,hx,hn,?_,fun p =>
    (mul_le_mul_of_nonneg_right h.cost (by positivity)).trans (hb p)⟩
  · have ht := congrArg star h.acts
    rwa [star_mul,hp.isSelfAdjoint.star_eq,show star V = V from h.sa,hy] at ht
  intro i hi
  apply hs.apply
  cases a <;> simpa [radius,width,coord] using hi

theorem Loops.fusion {Q : Input} (h : Loops Q) : Claim.Fusion Q := by
  obtain ⟨d,hd,hh⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with L hL
  intro inst hl
  refine ⟨(hL hl).1,?_⟩
  intro D hD
  obtain ⟨_,F,S,_,hI,_,hA⟩ := (hL hl).2 D hD
  refine ⟨F,S,fun a => ?_⟩
  obtain ⟨_,_,δ,_,hδ,X,Y,U,W,hs,ht,hx,hy,h₁,h₂,hu,hw⟩ := hA a
  exact ⟨hu.strip_action (band_proj D) hs hx (hI.saF a) h₁ hδ,
    hw.strip_action (band_proj D) ht hy (hI.saS a) h₂ hδ,
    hI.squareF a,hI.absorb a,hI.absorb' a,hI.squareS a,hI.cross a,hI.nonzero a⟩

end Ribbon
end Kitaev
