module

public import Chiral.BallMix

/-!
# A summable majorant for correlations of all translated words
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Filter Topology PlaneSpin SpinLimit WeakSpin Claim BulkCAR Paths
open scoped MatrixOrder

variable {Q : Input} {M e a F : ℝ} {X Y : Expr} {p q : Tile}

open Real

theorem summable_tile {t : ℝ} (ht : 0 < t) :
    Summable (fun p : Tile => exp (-t * size p)) := by
  let M (n : ℕ) := 4*((n:ℝ)+1)^2 * exp (-t * n)
  have hm : Summable M := by
    have hh (k : ℕ) := Real.summable_pow_mul_exp_neg_nat_mul k ht
    apply (((hh 2).add ((hh 1).mul_left 2) |>.add (hh 0)).mul_left 4).congr
    intro n
    unfold M
    ring
  apply summable_of_sum_le (c := ∑' n, M n) (fun p => (exp_pos _).le)
  intro T
  let f (n : ℕ) := exp (-t*n)
  have hh (p) (hp : p ∈ T) : size p ∈ T.image size := Finset.mem_image_of_mem size hp
  rw [← Finset.sum_fiberwise_of_maps_to' hh f]
  apply le_trans _ (hm.sum_le_tsum (T.image size) (fun n _ => by unfold M; positivity))
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (T.filter (fun p => size p = n)) ⊆ box n :=
    fun p hp => (mem_box p).mpr (Finset.mem_filter.mp hp).2.le
  have hd : ((T.filter (fun p => size p = n)).card:ℝ) ≤ (box n).card := by
    exact_mod_cast Finset.card_le_card hc
  exact mul_le_mul_of_nonneg_right (hd.trans (box_card n)) (exp_pos _).le

theorem bound_nonneg (hM : 0 < M) (hF : 0 < F) (X Y : Expr) (p q : Tile) :
    0 ≤ planeBound Q M a F X Y p q :=
  mul_nonneg (mul_nonneg (mul_nonneg (cost_pos Q hM hF _ _).le (exp_pos _).le)
    (weight_nonneg X)) (weight_nonneg Y)

theorem gap_weight {d k : ℕ} {v t : ℝ} (hv : 0 < v) :
    exp (-(v * (↑(d-k) : ℝ))) * exp (t * d) ≤
      exp (v * k) * exp (-(v-t)*d) := by
  have he : (d:ℝ) ≤ (↑(d-k) : ℝ) + k := by
    exact_mod_cast (show d ≤ d-k+k by omega)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he hv.le]

theorem summable_bound (hm : 0 < M) (hf : 0 < F) {t : ℝ} (hr : 0 < localRate Q M a)
    (ht : t < localRate Q M a) (X Y : Expr) :
    Summable (fun p : Tile => planeBound Q M a F X Y 0 p * exp (t*size p)) := by
  have hc := cost_pos Q hm hf X.span Y.span
  have hx := weight_nonneg X
  have hy := weight_nonneg Y
  apply ((summable_tile (sub_pos.mpr ht)).mul_left
    (localCost Q M F X.span Y.span * weight X * weight Y *
      exp (localRate Q M a * (↑(X.span+Y.span) : ℝ)))).of_norm_bounded
  intro p
  rw [Real.norm_of_nonneg (mul_nonneg (bound_nonneg hm hf _ _ _ _) (exp_pos _).le),
    planeBound,sub_zero]
  have h := gap_weight (d := size p) (k := X.span+Y.span) (t := t) hr
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ localCost Q M F X.span Y.span * weight X * weight Y)]

end Clustering
end Kitaev
