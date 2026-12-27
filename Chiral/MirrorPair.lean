module

public import Chiral.MirrorSignal
public import Chiral.SignalPhase

/-!
# Identical full spectra with opposite Chern numbers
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

/-- All energy levels at every side L ≥ 2, including all degeneracies. -/
def spectra (Q : Input) (n : ℕ) := levels (Q.H (n+2))

theorem spectra_mirror (Q : Input) : spectra (mirror Q) = spectra Q := by
  funext n
  exact mirror_levels (by omega : 2 ≤ n+2) Q

theorem mirror_amp (Q : Input) : (mirror Q).amp = Q.amp := by
  simp [Input.amp,mirror,reflect_size,Input.energy]

theorem mirror_magnetic (Q : Input) (g : Triple → ℝ) :
    magneticMass g (mirror Q) = magneticMass g Q := by
  simp [magneticMass,mirror,reflect_product,Input.energy,Input.axes]

theorem mirror_product (Q : Input) :
    Coupled.product (mirror Q).field = -Coupled.product Q.field := by
  simp [Coupled.product,Input.field,Coupled.normalize,Input.energy,mirror,reflectY,neg_div]

theorem Magnetic.pair (h : Magnetic ρ g) {C β : ℝ}
    (hc : 0 ≤ C) (hb : 0 < β) (hη : 0 < η) (hη' : η < 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ Q : Input,
    0 < Q.energy → Window ρ Q.axes → Q.κ = 0 → 0 < Q.amp → Q.amp < δ →
    β*Q.amp^3 ≤ |Coupled.product Q.field| → |Q.J| ≤ C*Q.energy*Q.amp →
      spectra (mirror Q) = spectra Q ∧
      Phase Q (magneticMass g Q) (A*Q.amp^(1-η)) (Coupled.product Q.h) ∧
      Phase (mirror Q) (magneticMass g Q) (A*Q.amp^(1-η)) (-Coupled.product Q.h) := by
  obtain ⟨A,δ,hA,hδ,hs⟩ := h C β η hc hb hη hη'
  refine ⟨A,δ,hA,hδ,?_⟩
  intro Q hk hw hκ ha ha' hp hj
  refine ⟨spectra_mirror Q,hs Q hk hw hκ ha ha' hp hj,?_⟩
  have hf := hs (mirror Q) hk hw (by simp [mirror,hκ]) (by rwa [mirror_amp])
    (by rwa [mirror_amp]) (by rwa [mirror_amp,mirror_product,abs_neg]) (by rwa [mirror_amp])
  rw [mirror_magnetic,mirror_amp,show (mirror Q).h = reflectY Q.h from rfl,
    reflect_product] at hf
  exact hf

end Claim
end Kitaev
