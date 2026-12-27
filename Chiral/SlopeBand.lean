module

public import Chiral.SlopeWindow

/-!
# Uniform quantitative fourth-gap bounds with varying exchange ratios
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

/-- The window is chosen before the direction cutoff and exchange allowance.
The bound concerns the actual fourth gap on each sufficiently large even torus. -/
theorem Magnetic.tight_band (h : Magnetic ρ g) (hg : Calibration ρ g) :
    ∃ w : ℝ, 0 < w ∧ w ≤ ρ ∧
    (∀ X, Window w X → 611688/1000 < g X ∧ g X < 612266/1000 ∧
      63578/10 < slope g X ∧ slope g X < 63628/10) ∧
    ∀ C β η : ℝ, 0 ≤ C → 0 < β → 0 < η → η < 1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
        0 < Q.energy → Window w Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
        β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
        Phase Q (magneticMass g Q) (A*Q.amp^(1-η)) (Coupled.product Q.h) ∧
        ∀ᶠ n in atTop, 63578/10 < scaledGap Q n ∧ scaledGap Q n < 63628/10 := by
  obtain ⟨w,e,hw,hw',he,hh⟩ := hg.tight
  refine ⟨w,hw,hw',?_,?_⟩
  · intro X hX
    obtain ⟨ha,hb,hs⟩ := hh X hX
    exact ⟨ha,hb,hs _ (by rw [sub_self,abs_zero]; positivity)⟩
  intro C β η hC hβ hη hη'
  obtain ⟨A,δ,hA,hδ,hf⟩ := h C β η hC hβ hη hη'
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((vanishing_power A (sub_pos.mpr hη') right_zero).eventually_lt_const he)
  refine ⟨A,min d δ,hA,lt_min hd hδ,?_⟩
  intro Q hk hX hκ ha ha' hb hj
  obtain ⟨hd',hδ'⟩ := lt_min_iff.mp ha'
  have hh' := hf Q hk (fun i => (hX i).trans_le hw') hκ ha hδ' hb hj
  refine ⟨hh',?_⟩
  filter_upwards [hh'.1.scaled] with n hn
  exact (hh _ hX).2.2 _ (hn.trans (mul_le_mul_of_nonneg_right
    (hs (show Q.amp ∈ Set.Ioo 0 d from ⟨ha,hd'⟩)).le (abs_nonneg _)))

end Claim
end Kitaev
