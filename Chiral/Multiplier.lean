module

public import Chiral.FluxDensity

/-!
# Spectral multipliers on energy differences, also at degeneracies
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

def val (A : Op d) (i : Fin (Fintype.card d)) := E A (i.val+1)

def act (A : Op d) (B : Frame d) (f : ℝ → ℝ) (V : Op d) :=
  ∑ i, ∑ j, f (val A i - val A j) • (pure (B i) * V * pure (B j))

theorem block_l (hb : Diagonalizes A B) (i : Fin (Fintype.card d)) :
    A * pure (B i) = val A i • pure (B i) := by
  rw [pure,mul_vecMulVec,hb.real_action,smul_vecMulVec]
  rfl

theorem block_r (ha : A.IsHermitian) (hb : Diagonalizes A B) (i : Fin (Fintype.card d)) :
    pure (B i) * A = val A i • pure (B i) := by
  have he := congrArg star (block_l hb i)
  rwa [star_mul,star_smul,star_trivial (val A i),show star A = A from ha,
    show star (pure (B i)) = pure (B i) from pure_hermitian _] at he

omit [DecidableEq d] in
theorem separated (hx : X * A = s • X) (hy : A * Y = t • Y) (hn : s ≠ t) : X * Y = 0 := by
  have hz : (s-t) • (X*Y) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← Matrix.mul_smul,← hx,← hy,mul_assoc,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

theorem by_blocks (B : Frame d)
    (h : ∀ i j, pure (B i) * X * pure (B j) = pure (B i) * Y * pure (B j)) : X = Y := by
  have he := congrArg (fun f : Fin (Fintype.card d) → Fin (Fintype.card d) → Op d =>
    ∑ i, ∑ j, f i j) (funext fun i => funext (h i))
  simpa only [← Finset.mul_sum,← Finset.sum_mul,sum_pure,mul_one,one_mul] using he

theorem sandwich (ha : A.IsHermitian) (hb : Diagonalizes A B)
    (hx : X * A = s • X) (hy : A * Y = t • Y) (f : ℝ → ℝ) (V : Op d) :
    X * act A B f V * Y = f (s-t) • (X * V * Y) := by
  have ht (i j) :
      f (val A i-val A j) • ((X*pure (B i)) * V * (pure (B j)*Y)) =
        f (s-t) • ((X*pure (B i)) * V * (pure (B j)*Y)) := by
    by_cases hi : s = val A i
    · by_cases hj : val A j = t
      · rw [hi,hj]
      rw [separated (block_r ha hb j) hy hj,mul_zero,smul_zero,smul_zero]
    rw [separated hx (block_l hb i) hi,zero_mul,zero_mul,smul_zero,smul_zero]
  simp only [act,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← mul_assoc X,mul_assoc (_ * V) (pure _),ht]
  simp only [← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,sum_pure,mul_one,one_mul]

theorem act_cross {p : Bit} (ha : A.IsHermitian) (hb : Diagonalizes A B)
    (hu : Commute U A) (hv : Cross V U p) (f : ℝ → ℝ) :
    Cross (act A B f V) U p := by
  apply by_blocks B
  intro i j
  have hx : pure (B i) * U * A = val A i • (pure (B i)*U) := by
    rw [mul_assoc,hu.eq,← mul_assoc,block_r ha hb,Matrix.smul_mul]
  have hy : A * (U * pure (B j)) = val A j • (U*pure (B j)) := by
    rw [← mul_assoc,hu.symm.eq,mul_assoc,block_l hb,Matrix.mul_smul]
  rw [← mul_assoc,mul_assoc _ U,Matrix.mul_smul,Matrix.smul_mul,← mul_assoc (pure _) U,
    sandwich ha hb (block_r ha hb i) hy,sandwich ha hb hx (block_l hb j),
    mul_assoc (pure _) V,← mul_assoc V,hv,Matrix.smul_mul,Matrix.mul_smul,
    smul_comm,← mul_assoc,← mul_assoc]

end Frequency
end Kitaev
