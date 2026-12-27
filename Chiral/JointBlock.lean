module

public import Chiral.DiracModes

/-!
# The full joint eigenspace in a fixed gauge sector
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {A U V X Y P : Op d} {B : Frame d} {s t : ℝ}

variable {Z : Op d}

theorem spectral_block (ha : A.IsHermitian) (s : ℝ) :
    ∃ P : Op d, IsStarProjection P ∧ ∀ V, P * V = V ↔ A * V = s • V := by
  obtain ⟨B,hb⟩ := eigenbasis_exists ha
  let f := fun i => if val A i = s then pure (B i) else 0
  let P := ∑ i, f i
  have hv : star P = P := by
    simp only [P,star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    split
    · exact pure_hermitian _
    exact star_zero _
  have he : A * P = s • P := by
    rw [show P = ∑ i, f i from rfl,Finset.mul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    split
    next hh => rw [block_l hb,hh]
    rw [mul_zero,smul_zero]
  have ht (V : Op d) (hx : A*V = s • V) : P*V = V := by
    have hu (i) : f i * V = pure (B i) * V := by
      unfold f
      split
      · rfl
      next hn => rw [zero_mul,separated (block_r ha hb i) hx hn]
    rw [show P = ∑ i, f i from rfl,Finset.sum_mul]
    simp only [hu,← Finset.sum_mul,sum_pure,one_mul]
  refine ⟨P,⟨ht P he,hv⟩,fun V => ⟨fun hh => ?_,ht V⟩⟩
  rw [← hh,← mul_assoc,he,Matrix.smul_mul]

theorem joint_block (ha : A.IsHermitian) (hz : IsStarProjection Z) (hc : Commute A Z) (s : ℝ) :
    ∃ P : Op d, IsStarProjection P ∧ ∀ V, P * V = V ↔ Z * V = V ∧ A * V = s • V := by
  obtain ⟨P,hp,he⟩ := spectral_block ha s
  have hv : A * P = s • P := (he P).mp hp.isIdempotentElem.eq
  have ht : P * (Z * P) = Z * P := (he _).mpr (by
    rw [← mul_assoc,hc.eq,mul_assoc,hv,Matrix.mul_smul])
  have hu := congrArg star ht
  simp only [star_mul,hp.isSelfAdjoint.star_eq,hz.isSelfAdjoint.star_eq,mul_assoc] at hu
  have hm : Commute P Z := hu.symm.trans ht
  refine ⟨P*Z,hp.mul hz hm,fun V => ?_⟩
  constructor
  · intro hv'
    constructor
    · rw [← hv',← mul_assoc,← mul_assoc,hm.symm.eq,mul_assoc P Z Z,hz.isIdempotentElem.eq]
    apply (he V).mp
    rw [← hv',← mul_assoc,← mul_assoc,hp.isIdempotentElem.eq]
  rintro ⟨h₁,h₂⟩
  rw [mul_assoc,h₁,(he V).mpr h₂]

end Frequency
end Kitaev
