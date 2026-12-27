module

public import Chiral.MirrorPair

/-!
# The unbiased spectrum cannot determine the orientation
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

/-- An explicit family giving the inverse spectral obstruction at arbitrarily
weak fields, with J=t, in every physically normalized exchange direction. -/
theorem Magnetic.twins (h : Magnetic ρ g) (hw : Window ρ X) (hX : energyUnit X = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      let Q := diagonalField X t 0
      spectra (mirror Q) = spectra Q ∧
      Phase Q (magneticMass g Q) (A*Q.amp^((1:ℝ)-1/2)) 1 ∧
      Phase (mirror Q) (magneticMass g Q) (A*Q.amp^((1:ℝ)-1/2)) (-1) := by
  obtain ⟨A,δ,hA,hδ,hf⟩ := h.pair (C := 1) (β := 1/27) (η := 1/2)
    zero_le_one (by norm_num) (by norm_num) (by norm_num)
  have hh : Tendsto (fun t : ℝ => 3*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.const_mul 3
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,hh.eventually_lt_const hδ] with t ht hδ'
  change 0 < t at ht
  let Q := diagonalField X t 0
  have hk : Q.energy = 1 := hX
  have hp : Q.amp = 3*t := diagonal_amp hX ht _
  have hb : 1/27*Q.amp^3 ≤ |Coupled.product Q.field| := by
    have hh' : Q.field = Q.h := by simp [Input.field,Coupled.normalize,hk,funext_iff]
    rw [hp,hh',show Coupled.product Q.h = t^3 from diagonal_product X t 0,
      abs_of_pos (pow_pos ht _)]
    exact le_of_eq (by ring)
  have hj : |Q.J| ≤ 1*Q.energy*Q.amp := by
    rw [hk,hp,show Q.J = t from rfl,abs_of_pos ht]
    linarith
  obtain ⟨hs,h₁,h₂⟩ := hf Q (by rw [hk]; norm_num) (by simp [Q,diagonal_axes hX,hw]) rfl
    (by rw [hp]; positivity) (by rwa [hp]) hb hj
  rw [show Coupled.product Q.h = t^3 from diagonal_product X t 0] at h₁ h₂
  exact ⟨hs,h₁.orient (by simp [pow_pos ht]) le_rfl,h₂.orient (by simp [pow_pos ht]) le_rfl⟩

end Claim
end Kitaev
