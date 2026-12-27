module

public import Chiral.SpinFibre

/-!
# A comparison proportional to the square of the support size
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open Majorana Real
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X J R S F Z : Op d} {P Q : Op n} {ε : ℝ} {α : ℂ}
variable {I : Finset n}

theorem Pair.deriv_patch (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (hl : ∀ i, i ∉ I → Commute (C i) X)
    (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (t : ℝ) :
    ‖slopeAt C D t R X‖ ≤ 2 * (I.card:ℝ)^2 * ε * ‖X‖ := by
  rw [slopeAt,rotor,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib,mean_real,mean_sum,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹))
  let f (i j : n) := ((-sin t*cos t:ℝ):ℂ) * (P i j-Q i j) *
    mean R (swept C D t (twice C X i j))
  have hi (i j : n) (hw : i ∉ I ∨ j ∉ I) : f i j = 0 := by
    have hz : twice C X i j = 0 := by
      rcases hw with ha|hb
      · simp [twice,diff,(hl i ha).eq]
      exact h.exterior (hl _ hb)
    simp [f,hz,swept,dress,mean]
  simp_rw [h.identity hx hp hq hr hc hd]
  change (2:ℝ)⁻¹ * ∑ i, ‖∑ j, f i j‖ ≤ _
  have ho : (∑ i, ‖∑ j, f i j‖) = ∑ i ∈ I, ‖∑ j, f i j‖ := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hn => by
      rw [Finset.sum_eq_zero (fun j _ => hi i j (.inl hn)),norm_zero]
  have hk (i : n) : (∑ j, f i j) = ∑ j ∈ I, f i j :=
    (Finset.sum_subset (Finset.subset_univ _) (fun j _ hn => hi i j (.inr hn))).symm
  rw [ho]
  calc
    _ ≤ (2:ℝ)⁻¹ * ∑ _i ∈ I, ∑ _j ∈ I, ε * (4 * ‖X‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      rw [hk]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h.term he he' hr t i j)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem Pair.compare_patch (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (hl : ∀ i, i ∉ I → Commute (C i) X)
    (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) :
    ‖mean R (swept C D (π/2) X) - mean R X‖ ≤
      4 * (I.card:ℝ)^2 * ε * ‖X‖ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => mean R (swept C D t X))
    (a := 0) (b := π/2) (f' := fun t => slopeAt C D t R X)
    (fun t _ => (h.has_deriv R X t).hasDerivWithinAt)
    (fun t _ => h.deriv_patch hx hp hq hr hc hd hl he he' t) _ (Set.right_mem_Icc.mpr (by positivity))
  have hz : swept C D 0 X = X := by simp [swept,dress,flow_zero]
  rw [hz,sub_zero] at hh
  have ht := mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (show 0 ≤ (I.card:ℝ)^2 * ε * ‖X‖ by positivity)
  exact hh.trans (by linarith only [ht])

theorem Pair.patch_bound (h : Pair C D) (hx : ∀ j, Commute (D j) X)
    (hp : Polar P) (hq : Polar Q) (hr : State R)
    (hc : EmptyRows C P R) (hd : EmptyRows D Q R) (hl : ∀ i, i ∉ I → Commute (C i) X)
    (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (hz : Z * R = R) (hzc : ∀ i, Commute Z (C i)) (hzd : ∀ i, Commute Z (D i))
    (hf : F.IsHermitian) (hs : ∀ V, Z * V = V → EmptyRows C Q V → F * V = V)
    (hu : F * X * F = α • F) :
    ‖α - mean R X‖ ≤ 4 * (I.card:ℝ)^2 * ε * ‖X‖ := by
  have hh := h.compare_patch hx hp hq hr hc hd hl he he'
  rwa [swept,end_mean (flow_unit h.skew _) hr hf
    (hs _ (h.sector hz hzc hzd _) (h.exchange hd)) hu] at hh

theorem Graded.patch_bound (h : Graded C J) (hx : Commute J X)
    (hp : Polar P) (hq : Polar Q) (hr : State R) (ht : State S)
    (hc : form C P * R = 0) (hd : form C Q * S = 0) (hl : ∀ i, i ∉ I → Commute (C i) X)
    (he : CloseOn C X P Q ε)
    (he' : 0 ≤ ε) (hz : Z * R = R) (hzc : ∀ i, Commute Z (C i)) (hzj : Commute Z J)
    (hf : F.IsHermitian) (hs : ∀ V, Z * V = V → form C Q * V = 0 → F * V = V)
    (hu : F * X * F = α • F) :
    ‖α - mean R X‖ ≤ 4 * (I.card:ℝ)^2 * ε * ‖X‖ := by
  rw [← tensor_mean R ht X]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (NonUnitalStarAlgHom.norm_apply_le left X) (by positivity))
  refine h.tensor.patch_bound (fun j => tensor_comm hx (C j)) hp hq (tensor_state hr ht)
    ?_ ?_ (I := I) (fun i hi => (hl i hi).map left) ?_ he' (Z := left Z) ?_ (fun i => (hzc i).map left)
    (fun i => (tensor_comm hzj.symm (C i)).symm) (F := left F) ?_ ?_ ?_
  · rw [empty_iff hp,form_left,left_app,← mul_kronecker_mul,hc,zero_kronecker]
  · rw [empty_iff hq,form_right _ h.refl,right_app,← mul_kronecker_mul,hd,kronecker_zero]
  · exact fun i j hi hj => he i j (fun u => hi (u.map left)) (fun u => hj (u.map left))
  · rw [left_app,← mul_kronecker_mul,hz,one_mul]
  · rw [IsHermitian,← star_eq_conjTranspose,← map_star,hf.star_eq]
  · intro V hv hk
    rw [empty_iff hq,form_left] at hk
    exact tensor_support hs V hv hk
  rw [← map_mul,← map_mul,hu,map_smul]


end Swap
end Kitaev
