module

public import Chiral.RouteLocal

/-!
# Absorbing all volume factors at a fixed fraction of the side length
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

def routeFactor (a v g : ℝ) :=
  (24/g * (3*a+32*a^2) + 1) * (768/exponent (v+1) g)^6

theorem sixth {L n : ℕ} (ht : 0 < t) (hL : L ≤ 64*n) :
    (L:ℝ)^6 * exp (-(t*n)) ≤ (768/t)^6 * exp (-(t/128*L)) := by
  have he : (L:ℝ) ≤ 768/t * exp (t*L/768) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [add_one_le_exp (t*L/768)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg L) he 6)
    (exp_pos _).le).trans
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (L:ℝ) ≤ 64*n := by exact_mod_cast hL
  rw [exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem trip_decay {L : ℕ} (hL : 64 ≤ L) (ha : 0 ≤ a) (hg : 0 < g) (v : ℝ) :
    tripCost a v g (L/32) L ≤ routeFactor a v g * exp (-(exponent (v+1) g/128*L)) := by
  let u := exponent (v+1) g
  have hu : 0 < u := exponent_pos _ hg
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have he : 3*L^2*a + 32*L^6*a^2 ≤ (3*a+32*a^2)*(L:ℝ)^6 := by
    have hh := pow_le_pow_right₀ hl (show 2 ≤ 6 by decide)
    linarith only [mul_le_mul_of_nonneg_right hh ha]
  have hk : 24/g*(3*L^2*a + 32*L^6*a^2)+1 ≤ (24/g*(3*a+32*a^2)+1)*(L:ℝ)^6 := by
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24/g),one_le_pow₀ hl (n := 6)]
  rw [tripCost,small,← mul_assoc,← add_one_mul,routeFactor]
  conv_rhs => rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans
  rw [mul_assoc (_+1) ((L:ℝ)^6)]
  exact mul_le_mul_of_nonneg_left (sixth hu (by omega)) (by positivity)

theorem route_rate {L : ℕ} (hL : 64 ≤ L) (ha : 0 ≤ a) (hg : 0 < g) (v : ℝ)
    (hs : 0 ≤ s) (t : ℝ) :
    routeError a v g (L/32) L (s*exp (-(t*L))) ≤
      (2*s + 8*routeFactor a v g) * exp (-(min t (exponent (v+1) g/128)*L)) := by
  have hp : 0 ≤ routeFactor a v g := by unfold routeFactor; positivity
  rw [routeError,← mul_assoc 2,add_mul,mul_assoc 8]
  apply add_le_add (mul_le_mul_of_nonneg_left _ (by positivity))
    (mul_le_mul_of_nonneg_left ((trip_decay hL ha hg v).trans _) (by norm_num))
  · rw [exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hp
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

end Thermal
end Kitaev
