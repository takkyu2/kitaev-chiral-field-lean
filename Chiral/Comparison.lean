module

public import Chiral.Rotation

/-!
# Norm control of a vacuum comparison by a local covariance block
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Real Majorana

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X R F W : Op d} {P Q : Op n} {ε : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem Pair.twice_bound (h : Pair C D) (X : Op d) (i j : n) :
    ‖twice C X i j‖ ≤ 4 * ‖X‖ := by
  have hu (i : n) (A : Op d) : ‖C i * A‖ = ‖A‖ :=
    CStarRing.norm_coe_unitary_mul ⟨_,(h.left i).unit⟩ _
  have hv (i : n) (A : Op d) : ‖A * C i‖ = ‖A‖ :=
    CStarRing.norm_mul_coe_unitary _ ⟨_,(h.left i).unit⟩
  have he : ‖diff C X i‖ ≤ 2 * ‖X‖ := by
    apply (norm_sub_le _ _).trans
    rw [hu,hv,two_mul]
  rw [twice]
  apply (norm_add_le _ _).trans
  rw [hu,hv]
  linarith

def slopeAt (C D : n → Op d) (t : ℝ) (R X : Op d) :=
  mean R (rotor C D * swept C D t X - swept C D t X * rotor C D)

omit [DecidableEq n] in
theorem Pair.has_deriv (h : Pair C D) (R X : Op d) (t : ℝ) :
    HasDerivAt (fun u => mean R (swept C D u X)) (slopeAt C D t R X) t :=
  (evaluate R).hasFDerivAt.comp_hasDerivAt t (flow_deriv h.skew X t)

/-- Only entries with both Majoranas in the actual support enter the bound. -/
def CloseOn (C : n → Op d) (X : Op d) (P Q : Op n) (ε : ℝ) :=
  ∀ i j, ¬Commute (C i) X → ¬Commute (C j) X → ‖P i j - Q i j‖ ≤ ε

omit [DecidableEq n] in
theorem Pair.term (h : Pair C D) (he : CloseOn C X P Q ε) (he' : 0 ≤ ε)
    (hr : State R) (t : ℝ) (i j : n) :
    ‖((-sin t * cos t:ℝ):ℂ) * (P i j-Q i j) * mean R (swept C D t (twice C X i j))‖ ≤
      ε * (4 * ‖X‖) := by
  by_cases hi : Commute (C i) X
  · have hz : twice C X i j = 0 := by simp [twice,diff,hi.eq]
    simp only [hz,swept,dress,mul_zero,zero_mul,mean,trace_zero,norm_zero]
    positivity
  by_cases hj : Commute (C j) X
  · simp only [h.exterior hj,swept,dress,mul_zero,zero_mul,mean,trace_zero,norm_zero]
    positivity
  have hw : ‖((-sin t*cos t:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_mul (Real.abs_sin_le_one t) (Real.abs_cos_le_one t) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have ht : ‖mean R (swept C D t (twice C X i j))‖ ≤ 4 * ‖X‖ := by
    apply (norm_mean_le hr _).trans
    rw [swept,norm_dress (flow_unit h.skew _)]
    exact h.twice_bound _ _ _
  rw [norm_mul,norm_mul]
  exact mul_le_mul ((mul_le_mul hw (he i j hi hj) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)) ht (norm_nonneg _) he'

theorem Pair.deriv_bound (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (t : ℝ) :
    ‖slopeAt C D t R X‖ ≤ 2 * (Fintype.card n:ℝ)^2 * ε * ‖X‖ := by
  rw [slopeAt,rotor,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib,mean_real,mean_sum,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹))
  calc
    _ ≤ (2:ℝ)⁻¹ * ∑ _i : n, ∑ _j : n, ε * (4 * ‖X‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      rw [h.identity hx hp hq hr hc hd]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h.term he he' hr t i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem Pair.compare (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) :
    ‖mean R (swept C D (π/2) X) - mean R X‖ ≤
      4 * (Fintype.card n:ℝ)^2 * ε * ‖X‖ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => mean R (swept C D t X))
    (a := 0) (b := π/2) (f' := fun t => slopeAt C D t R X)
    (fun t _ => (h.has_deriv R X t).hasDerivWithinAt)
    (fun t _ => h.deriv_bound hx hp hq hr hc hd he he' t) _ (Set.right_mem_Icc.mpr (by positivity))
  have hz : swept C D 0 X = X := by simp [swept,dress,flow_zero]
  rw [hz,sub_zero] at hh
  have ht := mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (show 0 ≤ (Fintype.card n:ℝ)^2 * ε * ‖X‖ by positivity)
  exact hh.trans (by linarith only [ht])

end Swap
end Kitaev
