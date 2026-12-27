module

public import Chiral.GapOverlap

/-!
# Ordered energies and the entire gapped band under an arbitrary unitary
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}
variable {K U V Q : Op d} {D : Frame d}

theorem E_dress (hu : U ∈ unitary (Op d)) (H : Op d) (k : ℕ) :
    E (dress U H) k = E H k := by
  have he : (dress U H).charpoly = H.charpoly := by
    rw [dress,charpoly_mul_comm,← mul_assoc,hu.1,one_mul]
  rw [E,E,levels,levels,he]

theorem transform_block (hu : U ∈ unitary (Op d)) (hf : Diagonalizes H F) (j : Idx d) :
    dress U H * (U * pure (F j)) = val H j • (U * pure (F j)) := by
  rw [dress,← mul_assoc, mul_assoc _ (star U) U,hu.1,mul_one,
    mul_assoc,block_l hf,Matrix.mul_smul]

theorem band_covariant (hu : U ∈ unitary (Op d)) (hh : H.IsHermitian)
    (hf : Diagonalizes H F) (hD : Diagonalizes (dress U H) D) (hs : E H 3 < E H 4) :
    band D = dress U (band F) := by
  have he : band D * U = U * band F := by
    have hz (i j : Idx d) (h : val H i ≠ val H j) : pure (D i) * (U * pure (F j)) = 0 := by
      have hj := block_r (dress_herm U hh) hD i
      rw [val,E_dress hu] at hj
      exact separated hj (transform_block hu hf j) h
    have ht (i j : Idx d) (hi : i.val < 3) (hj : ¬j.val < 3) : val H i < val H j := by
      have hm := apart hh (le_refl _) hi hj
      linarith
    have h (i j : Idx d) :
        pure (D i) * (band D * U) * pure (F j) = pure (D i) * (U * band F) * pure (F j) := by
      rw [← mul_assoc (pure _) (band D),mul_first,mul_assoc _ (U * band F),
        mul_assoc U (band F),first_mul]
      split
      next hi =>
        split
        · rw [mul_assoc]
        next hj => rw [mul_assoc,hz _ _ (ht i j hi hj).ne,mul_zero,mul_zero]
      next hi =>
        split
        next hj => rw [zero_mul,zero_mul,hz _ _ (ht j i hj hi).ne']
        simp
    have hd := congrArg (fun f : Idx d → Idx d → Op d => ∑ i, ∑ j, f i j)
      (funext fun i => funext (h i))
    simpa only [← Finset.mul_sum,← Finset.sum_mul,sum_pure,mul_one,one_mul] using hd
  rw [dress,← he,mul_assoc,hu.2,mul_one]

end Thermal
end Kitaev
