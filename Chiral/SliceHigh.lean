module

public import Chiral.HighRows
public import Chiral.Slice

/-!
# The physical vacuum in a flat sector kills the high-frequency rows
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {A B X : Op n} {P : Op d} {i : n}

omit [DecidableEq n] in
theorem empty_square (hz : form U (star A * A)*P = 0) : EmptyRows U A P := by
  rw [form_sq,Matrix.smul_mul,smul_eq_zero,or_iff_right (by norm_num : (2:ℝ)⁻¹ ≠ 0)] at hz
  have hv := congrArg (star P * ·) hz
  rw [mul_zero,Finset.sum_mul,Finset.mul_sum] at hv
  have hu (j : n) : star P * (star (row U A j) * row U A j * P) =
      star (row U A j * P) * (row U A j * P) := by rw [star_mul]; simp only [mul_assoc]
  simp_rw [hu] at hv
  have hh (j : n) : row U A j * P = 0 :=
    star_mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => star_mul_self_nonneg _)).mp hv j (Finset.mem_univ _))
  exact hh

theorem vacuum_rows (h : Legs U) (ha : star A = A) (hs : Aᵀ = -A)
    (hp : form U A * P = floorEnergy A • P) (t : ℝ) (ht : 0 < t)
    (c : Chart A) : EmptyRows U (c.eval (mask t)) P := by
  have he : form U (energyPart A) * P = 0 := by
    rw [energyPart,← h.excess ha hs,sub_mul,Matrix.smul_mul,one_mul,hp,sub_self]
  have hv := (c.masked ht).2
  rw [c.star_eval] at hv
  have hu : 0 ≤ c.eval (mask t) * c.eval (mask t) := by
    simpa only [c.star_eval] using star_mul_self_nonneg (c.eval (mask t))
  have hw := annihilate (form_nonneg U (smul_nonneg ht.le hu)) (form_mono U hv) he
  rw [form_real,Matrix.smul_mul,smul_eq_zero,or_iff_right ht.ne'] at hw
  apply empty_square
  rwa [c.star_eval]

variable {L : ℕ} [NeZero L] {g : Gauge L} {x y κ t : ℝ} {P : Obs L}

theorem slice_energy (hL : 2 ≤ L) (h : Slice g x y κ P) :
    form leg (matrix g x y κ) * P = loopEnergy g x y κ • P := by
  rw [← h.action,← h.support,← mul_assoc,form_exact hL,← mul_assoc]

theorem slice_high (hL : 2 ≤ L) (h : Slice g x y κ P) (ht : 0 < t) :
    EmptyRows leg (high g x y κ t) P :=
  vacuum_rows (legs L) (matrix_star _ _ _ _) (matrix_skew _ _ _ _)
    (slice_energy hL h) _ (by positivity) (chart (matrix_star _ _ _ _))

end Shell
end Kitaev
