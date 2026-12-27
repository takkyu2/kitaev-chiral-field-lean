module

public import Chiral.PureDirection

/-!
# A common angular bound on every compact set of admissible directions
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

theorem inclination_continuous (hv : ∀ v ∈ S, Coupled.product v ≠ 0) :
    ContinuousOn inclination S := by
  have hn : Continuous (fun v : Triple => |Coupled.product v|) := by
    unfold Coupled.product
    fun_prop
  have hd : Continuous (fun v : Triple => magSize v ^ 3) := by
    unfold magSize
    fun_prop
  exact hn.continuousOn.div hd.continuousOn fun v h => (pow_pos (mag_pos (hv v h)) 3).ne'

/-- A compact set of directions need not be contained in a single octant. -/
theorem compact_sector (hS : IsCompact S) (hv : ∀ v ∈ S, Coupled.product v ≠ 0) :
    ∃ β : ℝ, 0 < β ∧ ∀ v ∈ S, β ≤ inclination v := by
  by_cases h : S.Nonempty
  · obtain ⟨v,hv',hm⟩ := hS.exists_isMinOn h (inclination_continuous hv)
    exact ⟨_,inclination_pos (hv v hv'),fun _ hw => hm hw⟩
  exact ⟨1,zero_lt_one,fun v h' => (h ⟨v,h'⟩).elim⟩

theorem pure_on_sector (hv : ∀ v ∈ S, Coupled.product v ≠ 0)
    (hb : ∀ v ∈ S, β ≤ inclination v) (hk : 0 < Q.energy)
    (hw : Window radius Q.axes) (hκ : Q.κ = 0)
    (h : ∃ v ∈ S, ∃ t : ℝ, t ≠ 0 ∧ Q.h = t • v)
    (hj : |Q.J| ≤ C * Q.energy * Q.amp) :
    WeakSpin.Pure Q β C := by
  obtain ⟨v,hv',t,ht,hh⟩ := h
  have hp := WeakSpin.Pure.of_direction hk hw hκ (hv v hv') ht hh hj
  exact ⟨hk,hw,hκ,hp.amp,(mul_le_mul_of_nonneg_right (hb v hv')
    (pow_pos hp.amp _).le).trans hp.tilt,hj⟩

end Claim
end Kitaev
