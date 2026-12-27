module

public import Chiral.SpokeTests
public import Chiral.SpokeChecks
public import Chiral.SpokeReadout
public import Chiral.SpokeValid

/-!
# Integer certificates as simultaneous estimates on a physical vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {D : Ladder d} {x y z w j k : Col} {n m i : ℕ}

theorem read_tests (hr : State R) (hf : Moving radialChain T R P D) (hp : P*R = R) :
    Tests R (trial D P primaryZ) (shadow D (weightCol (rotate 1 primaryZ)))
      (shadow D (deltaZ primaryW primaryZ)) (shadow D (deltaW primaryW))
      (shadow D (deltaJ primaryZ adjointZ)) (shadow D (deltaK adjointZ adjointW))
      (ket D adjointZ) (ket D adjointW) := by
  obtain ⟨hw,hz,hj,hk,_,hy,hb⟩ := inputs
  have w := read_bounds hw
  have z := read_bounds hz
  have j := read_bounds hj
  have k := read_bounds hk
  have y := read_bounds hy
  have fw := w_valid w.1 w.2.1
  have fz := z_valid w.1 z.1 z.2.1
  have fj := j_valid y.1 y.2.1 j.1 j.2.1
  have fk := k_valid j.1 k.1 k.2.1
  constructor
  · have h₀ := dot_read hr hf z.1 (weight_valid y.1 y.2.1) residual_j.2
    have h₁ := scalar_read hr hf z.1 hb
    have h₂ := dot_read hr hf j.1 fz residual_z.2
    have h₃ := dot_read hr hf k.1 fw residual_w.2
    have hv : Wick.scalar R (trial D P primaryZ) = Wick.scalar R (ket D primaryZ) := by
      simpa only [gram,star_one,mul_one,one_mul,Wick.scalar] using
        gr_right (trial_R hp D primaryZ) 1 1
    rw [testValue,gr_left hr (star_one _) (trial_R hp _ _),hv,
      gram_symm hr (star_one _) (shadow D (deltaZ _ _)),
      gram_symm hr (star_one _) (shadow D (deltaW _))]
    norm_num only [Int.cast_ofNat] at h₀ h₂ h₃
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · simpa only [Int.cast_pow,Int.cast_ofNat] using
      power_read hr hf fw (by norm_num) residual_w.1
  · simpa only [Int.cast_pow,Int.cast_ofNat] using
      power_read hr hf fz (by norm_num) residual_z.1
  · simpa only [Int.cast_ofNat] using power_read hr hf fj (by norm_num) residual_j.1
  · simpa only [Int.cast_ofNat] using power_read hr hf fk (by norm_num) residual_k

end Defect.Spokes
end Kitaev
