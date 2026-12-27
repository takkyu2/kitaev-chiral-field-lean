module

public import Chiral.CompactSector
public import Chiral.SpatialResults
public import Chiral.SignalPhase

/-!
# A common cutoff and the limsup in Theorem I for compact sets of directions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim
open Filter Topology WeakSpin Bloch
open scoped MatrixOrder

variable {Q : Input} {S : Set Triple} {C β η σ M e f : ℝ}

/-- The same weak-field cutoff and relative error constant work in every
direction of S and for the entire family of spatial profiles. -/
def CompactBound (S : Set Triple) (C η : ℝ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window radius Q.axes → Q.κ = 0 →
    (∃ v ∈ S, ∃ t : ℝ, t ≠ 0 ∧ Q.h = t • v) →
    |Q.J| ≤ C*Q.energy*Q.amp → Q.amp < δ →
      let M := magneticMass cubic Q
      let e := A*Q.amp^(1-η)
      let σ := Coupled.product Q.h
      0 < Q.amp ∧ σ ≠ 0 ∧ Phase Q M e σ ∧ Spatial Q M e σ ∧
        Filter.limsup (fun n => |fourthGap Q n / M - 1|) atTop ≤ e

theorem Magnetic.compact_bound (h : Magnetic radius cubic)
    (hS : IsCompact S) (hv : ∀ v ∈ S, Coupled.product v ≠ 0)
    (hC : 0 ≤ C) (hη : 0 < η) (hη' : η < 1) :
    CompactBound S C η := by
  obtain ⟨β,hβ,hb⟩ := compact_sector hS hv
  obtain ⟨A,δ,hA,hδ,hu⟩ := h C β η hC hβ hη hη'
  obtain ⟨B,γ,_,hγ,hs⟩ := spatial_magnetic hC hβ hη hη'
  refine ⟨max A B,min δ γ,hA.trans_le (le_max_left _ _),lt_min hδ hγ,?_⟩
  intro Q hk hw hκ hd hj hL
  have hp := pure_on_sector hv hb hk hw hκ hd hj
  have hz := hp.nonzero hβ
  have h₁ := hu Q hk hw hκ hp.amp (lt_min_iff.mp hL).1 hp.tilt hj
  have h₂ := hs Q hk hw hκ hp.amp (lt_min_iff.mp hL).2 hp.tilt hj
  have ht := (Real.rpow_pos_of_pos hp.amp (1-η)).le
  have hn : 0 < Coupled.product Q.h * Coupled.product Q.h := by
    rw [← sq]; exact sq_pos_of_ne_zero hz
  have h₃ := h₁.orient hn (mul_le_mul_of_nonneg_right (le_max_left A B) ht)
  exact ⟨hp.amp,hz,h₃,h₂.increase (mul_le_mul_of_nonneg_right (le_max_right A B) ht),
    h₃.1.limsup⟩

end Claim
end Kitaev
