module

public import Chiral.Protected
public import Chiral.Remove

/-!
# The output of the narrow filter remains inside the reference interval
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H J X Y Z D P Q R V W : Op d} {B F : Frame d} {s t u a b g e f : ℝ}

theorem channel_range (c : Chart H) (hj : J.IsHermitian) (hf : Diagonalizes J F)
    (hg : 0 < g) (hs : s+g ≤ t) (hy : J*Y = s • Y)
    (hk : ∀ i, val J i ≤ t → H * pure (F i) = val J i • pure (F i)) (X : Op d) :
    under c t * (channel J F g X * Y) = channel J F g X * Y := by
  have hu (i) : under c t * (pure (F i) * channel J F g X * Y) =
      pure (F i) * channel J F g X * Y := by
    by_cases hi : val J i ≤ t
    · rw [← mul_assoc,← mul_assoc,under_action c t (hk i hi),ite_eq_left hi]
    rw [channel,sandwich hj hf (block_r hj hf i) hy,low_zero hg
      (by linarith only [hs,hi,le_abs_self (val J i - s)] : g ≤ |val J i - s|),
      zero_smul,mul_zero]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
  rwa [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul,sum_pure,one_mul] at he

theorem channel_translate (hh : H.IsHermitian) (hf : Diagonalizes H F) (hg : 0 < g)
    (X : Op d) (z : ℂ) :
    channel H F g (X+z • (1:Op d)) = channel H F g X + z • (1:Op d) := by
  apply by_blocks F
  intro i j
  rw [channel,channel,sandwich hh hf (block_r hh hf i) (block_l hf j),
    mul_add,add_mul,mul_add,add_mul,sandwich hh hf (block_r hh hf i) (block_l hf j),
    Matrix.mul_smul,Matrix.smul_mul,mul_one]
  by_cases h : val H i = val H j
  · rw [h,sub_self,low_one hg (by rw [abs_zero]; positivity),one_smul,one_smul]
  rw [separated (block_r hh hf i) (block_l hf j) h,smul_zero,add_zero,add_zero]

end Iteration
end Kitaev
