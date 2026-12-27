module

public import Chiral.Transfer

/-!
# Full-frequency comparison, including zero vertical modes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {p x y : ℝ} {a : ι → ℂ} {X Y U : Op ι}

theorem pen_left (hu : U ∈ unitary (Op ι)) (p : ℝ) (A : Op ι) :
    pen p (U*A) = pen p A := by
  rw [pen,star_mul,← mul_assoc, mul_assoc (star A),hu.1,mul_one]; rfl

theorem logP_left (hu : U ∈ unitary (Op ι)) (p x : ℝ) (A X : Op ι) :
    logP p x (U*A) (U*X) = logP p x A X := by
  apply av_congr
  intro z _
  rw [← Matrix.mul_smul,← Matrix.mul_smul,← mul_add,pen_left hu]

theorem logP_diag (hp : 0 < p) (x : ℝ) (a b : ι → ℂ) :
    logP p x (diagonal a) (diagonal b) =
      ∑ i, av (fun z : ℂ => log (p + ‖a i + z * x * b i‖^2)) := by
  have he (z : ℂ) : diagonal a + z • x • diagonal b =
      diagonal (fun i => a i + z * x * b i) := by
    rw [← diagonal_smul,← diagonal_smul,diagonal_add]
    congr 1
    funext i
    rw [Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,mul_assoc]
  unfold logP
  simp only [he,ld_diag hp]
  refine av_sum (f := fun i (z : ℂ) => log (p + ‖a i + z * x * b i‖^2)) fun i => ?_
  apply circ_of_cont
  exact Continuous.log (by fun_prop) fun _ => by positivity

theorem logP_diag_flat (hp : 0 < p) (x : ℝ) (a : ι → ℂ) {b : ι → ℂ}
    (hb : ∀ i, ‖b i‖ = 1) : logP p x (diagonal a) (diagonal b) =
      logP p x (diagonal a) 1 := by
  rw [← diagonal_one,logP_diag hp,logP_diag hp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← av_rotate_right (fun z : ℂ => log (p + ‖a i + z * x * (1 : ℂ)‖^2)) (hb i)]
  simp [mul_right_comm _ (b i)]

theorem logP_all (hp : 0 < p) (x : ℝ) (ha : ∀ i, 0 < ‖a i‖)
    (hu : X ∈ unitary (Op ι)) : logP p x (diagonal a) X ≤ logP p x (diagonal a) 1 := by
  have hd (i : ι) : Domain ((0 : ℝ)^2) p (sqn a i) := by
    have hi := ha i
    refine ⟨sq_nonneg _,hp.le,by unfold sqn; positivity,?_⟩
    simp only [sqn,zero_pow (by decide : 2 ≠ 0),sub_zero]
    positivity
  have hw := diag_unit (twist_norm hd)
  have he : diagonal (twist a) * diagonal a = rd (fun i => √(sqn a i)) := by
    have hh := congrArg star (twist_polar hd)
    rw [star_star,star_mul,rd_star] at hh
    rw [hh,← mul_assoc,hw.2,one_mul]
  have hi : IsUnit (rd (fun i => √(sqn a i))) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,rd,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (hd i).dpos).ne'
  rw [← logP_left hw,← logP_left hw p x (diagonal a) 1,mul_one,he,rd,
    logP_diag_flat hp x _ (twist_norm hd)]
  exact hermitian_diagonal_bound hp (rd_herm _) hi ((unitary _).mul_mem hw hu) x

omit [Fintype ι] [DecidableEq ι] in
theorem vertical_positive (hy : 0 ≤ y) (hne : y ≠ 1) (ha : ∀ i, ‖a i‖ = 1)
    {w : ℂ} (hw : ‖w‖ = 1) (i : ι) : 0 < ‖vert y a w i‖ := by
  refine norm_pos_iff.mpr fun h => hne ?_
  have he : w * (y * a i) = -(1 : ℂ) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  simpa [norm_mul,hw,ha,Real.norm_eq_abs,abs_of_nonneg hy] using congrArg norm he

theorem doubleLog_cont (hp : 0 < p) (x : ℝ) (X Y : Op ι) :
    Continuous (fun y => doubleLog p x y X Y) := by
  apply continuous_av
  exact cont_logP (E := ℝ × ℂ) (f := fun z => (1 : Op ι) + z.2 • z.1 • Y) hp x X
    (by fun_prop)

theorem include_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : ℝ, 0 ≤ y → y ≠ 1 → f y ≤ g y) (hy : 0 ≤ y) :
    f y ≤ g y := by
  by_cases he : y = 1
  · subst y
    apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Set.Iio 1))
      (hg.continuousWithinAt (s := Set.Iio 1))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with u hu hu'
    exact h u (le_of_lt hu') (ne_of_lt hu)
  exact h y hy he

theorem log_global (hp : 0 < p) (x : ℝ) (hy : 0 ≤ y)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    doubleLog p x y X Y ≤ doubleLog p x y (1 : Op ι) 1 := by
  obtain ⟨A,hA,a,ha,h,_⟩ := vertical_reduce hX hY
  apply include_one (doubleLog_cont hp x _ _) (doubleLog_cont hp x _ _) _ hy
  intro v hv hne
  rw [h,← flat_log hp x v ha,dlog_diag,dlog_diag]
  exact av_mono (cont_vertical hp _ _ _ _) (cont_vertical hp _ _ _ _) fun _ hw =>
    logP_all hp x (vertical_positive hv hne ha hw) hA

theorem log_penalty (hp : 0 < p) (hpx : 4*x^2 ≤ p) (hy : 0 ≤ y)
    (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    doubleLog p x y X Y + 3/5*(1/3)*x^2*y^2*comm2 X Y * (p/(1+y^2+p+x^2)^4) ≤
      doubleLog p x y (1 : Op ι) 1 := by
  obtain ⟨A,hA,a,ha,h,he⟩ := vertical_reduce hX hY
  rw [h,he]
  refine include_one (f := fun v => doubleLog p x v A (diagonal a) +
    3/5*(1/3)*x^2*v^2*comm2 A (diagonal a) * (p/(1+v^2+p+x^2)^4)) ?_
      (doubleLog_cont hp x _ _) ?_ hy
  · refine Continuous.add (doubleLog_cont hp x _ _) ?_
    exact Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
      fun _ => by positivity)
  intro v hv hne
  have hd (w : ℂ) (hw : ‖w‖ = 1) (i : ι) : Domain (x^2) p (sqn (vert v a w) i) := by
    have hpos : 0 < sqn (vert v a w) i := pow_pos (vertical_positive hv hne ha hw i) _
    exact ⟨sq_nonneg _,hp.le,hpos,by linarith⟩
  exact averaged_loss hp ha hd hA (by norm_num) fun w hw i => (hd w hw i).high hpx

end FluxBound
end Kitaev
