module

public import Chiral.BathNorm

/-!
# Norm bounds for multiplication by the energy and for the realized channels
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

variable {s : Profile} {p q : ℝ → ℝ}

theorem size_swap (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    size L s (p-q) = size L s (q-p) := by rw [← size_neg,neg_sub]

theorem size_sub (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    size L s (p-q) ≤ size L s p + size L s q := by
  simpa only [size_neg,sub_eq_add_neg] using size_add L s p (-q)

theorem size_lip (L : ℕ) [NeZero L] (s : Profile) (p q : ℝ → ℝ) :
    |size L s p - size L s q| ≤ size L s (p-q) := by
  have h := size_add L s (p-q) q
  have g := size_add L s (q-p) p
  rw [sub_add_cancel] at h g
  rw [size_swap L s q p] at g
  rw [abs_le]
  constructor <;> linarith

theorem size_zero (L : ℕ) [NeZero L] (s : Profile) : size L s 0 = 0 := by
  simp [size,integrate,mean_const]

theorem size_sup (L : ℕ) [NeZero L] (s : Profile) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |p x| ≤ u) : size L s p ≤ u := by
  apply le_of_sq_le_sq _ hu
  rw [size_sq]
  apply le_trans _ (mean_const (L := L) (u^2)).le
  apply mean_mono
  intro k
  rw [← sq]
  refine (mul_le_of_le_one_right (sq_nonneg _) (mass_bound s k).2).trans ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _ (frac_mem k)) _

theorem raise_bound (L : ℕ) [NeZero L] (s : Profile) (p : ℝ → ℝ) :
    size L s (raise p) ≤ 6 * size L s p := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (size_nn _ _ _))
  rw [size_sq,mul_pow,size_sq,integrate,integrate,← mean_scale]
  apply mean_mono
  intro k
  have ht := pow_le_one₀ (frac_mem k).1 (frac_mem k).2 (n := 2)
  have h := mul_le_of_le_one_left
    (mul_nonneg (sq_nonneg (p (energyFrac k))) (mass_bound s k).1) ht
  unfold raise
  linarith only [h]

variable {C : Cell L → Op d} {T R P : Op d}

theorem norm_anti {X : Op d} {u : ℝ} (hu : 0 ≤ u)
    (h : anti (star X) X = (↑(u^2:ℝ):ℂ) • (1:Op d)) : ‖X‖ ≤ u := by
  apply le_of_sq_le_sq _ hu
  rw [sq,← CStarRing.norm_star_mul_self,CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one,← Complex.coe_smul,← h]
  exact le_add_of_nonneg_right (mul_star_self_nonneg _)

theorem Modes.norm_lift (h : Modes T R P C) (s : Bool) (p : ℝ → ℝ) :
    ‖lift C s p‖ ≤ size L (.signed s) p := by
  apply norm_anti (size_nn _ _ _)
  rw [size_sq,h.car_lift,ite_eq_left rfl,signed_eq]

theorem Modes.norm_action (h : Modes T R P C) (s : Bool) (p : ℝ → ℝ) :
    ‖action T (lift C s p)‖ ≤ 6 * size L (.signed s) p := by
  rw [h.evolve_lift]
  exact (h.norm_lift s _).trans (raise_bound L (.signed s) p)

end Bath

end Defect
end Kitaev
