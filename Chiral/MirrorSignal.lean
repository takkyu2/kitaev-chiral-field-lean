module

public import Chiral.FieldMirror
public import Chiral.SignalModel

/-!
# An isospectral partner and a single bias of fixed sign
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

theorem reflect_product (h : Triple) :
    Coupled.product (reflectY h) = -Coupled.product h := by
  simp [Coupled.product,reflectY]

theorem reflect_size (h : Triple) : magSize (reflectY h) = magSize h := by
  simp [magSize,reflectY]

theorem mirror_q (Q : Input) : (mirror Q).q = Q.q := by
  simp [Input.q,Input.energy,mirror,reflect_size]

theorem mirror_z (Q : Input) (g : Triple → ℝ) :
    signedMass g (mirror Q) = -signedMass g Q := by
  change -Q.κ/Q.energy + g Q.axes*Coupled.product (reflectY Q.h)/Q.energy^3 = _
  rw [signedMass,reflect_product]
  ring

theorem mirror_mass (Q : Input) (g : Triple → ℝ) : mixedMass g (mirror Q) = mixedMass g Q := by
  rw [mixedMass,mirror_z,abs_neg]
  rfl

theorem mirror_bias (Q : Input) (b : ℝ) : bias (mirror Q) b = mirror (bias Q (-b)) := by
  rw [bias,mirror_q]
  simp [mirror,bias,Input.energy,add_comm]

theorem mirror_gap (Q : Input) (n : ℕ) : fourthGap (mirror Q) n = fourthGap Q n := by
  unfold fourthGap E
  simp only [mirror_levels (by omega : 2 ≤ n+1+(n+1))]

theorem mirror_contrast (Q : Input) (n : ℕ) : contrast (mirror Q) n = -contrast Q n := by
  rw [contrast,contrast,mirror_bias,mirror_bias,neg_neg,mirror_gap,mirror_gap]
  ring

/-- For zero central three-spin strength a single positive bias suffices.
Keep it fixed and reverse only the y component of the field. -/
theorem fixed_bias (Q : Input) (hκ : Q.κ = 0) (n : ℕ) :
    contrast Q n = (fourthGap (bias Q 27) n -
      fourthGap (bias {Q with h := reflectY Q.h} 27) n)/2 := by
  have hm : {Q with h := reflectY Q.h} = mirror Q := by simp [mirror,hκ]
  rw [hm,mirror_bias,mirror_gap,contrast]

end Claim
end Kitaev
