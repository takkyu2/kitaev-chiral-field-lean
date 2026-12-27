module

public import Chiral.MainStatement

/-!
# Directional derivatives and symmetry of the two angular derivatives
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Berry
open Real Filter Topology
open scoped MatrixOrder

abbrev Coord := ℝ × ℝ
abbrev Scalar := Coord → ℝ
def e₁ : Coord := (1,0)
def e₂ : Coord := (0,1)
def D (v : Coord) (g : Scalar) (p : Coord) := fderiv ℝ g p v

variable {p u v : Coord} {a b : Scalar}

theorem D_smooth (ha : ContDiff ℝ 2 a) (v : Coord) :
    ContDiff ℝ 1 (D v a) :=
  (ha.fderiv_right (show 1 + 1 ≤ 2 by norm_num)).clm_apply contDiff_const

theorem D_cont (ha : ContDiffAt ℝ 1 a p) (v : Coord) :
    ContinuousAt (D v a) p :=
  (ha.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem D_swap (ha : ContDiff ℝ 2 a) (p u v : Coord) :
    D u (D v a) p = D v (D u a) p := by
  have hd := (ha.fderiv_right (show 1 + 1 ≤ 2 by norm_num)).differentiable one_ne_zero p
  have he (z w : Coord) : D z (D w a) p = fderiv ℝ (fderiv ℝ a) p z w := by
    unfold D
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [he,he]
  exact (ha.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

theorem D_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Coord → E} (hg : DifferentiableAt ℝ g p) (v : Coord) :
    HasDerivAt (fun r : ℝ => g (p + r • v)) (fderiv ℝ g p v) 0 := by
  have h : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have hg' : DifferentiableAt ℝ g (p + (0:ℝ) • v) := by simpa
  simpa [Function.comp_def] using hg'.hasFDerivAt.comp_hasDerivAt 0 h

theorem D₁ {t s : ℝ} (ha : DifferentiableAt ℝ a (t,s)) :
    HasDerivAt (fun r : ℝ => a (r,s)) (D e₁ a (t,s)) t :=
  ha.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))

theorem D₂ {t s : ℝ} (ha : DifferentiableAt ℝ a (t,s)) :
    HasDerivAt (fun r : ℝ => a (t,r)) (D e₂ a (t,s)) s :=
  ha.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

theorem D_add (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D v (a + b) p = D v a p + D v b p := by
  simp only [D,fderiv_add ha hb,_root_.add_apply]

theorem D_sub (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D v (a - b) p = D v a p - D v b p := by
  simp only [D,fderiv_sub ha hb,_root_.sub_apply]

theorem D_neg (a : Scalar) (v p : Coord) : D v (-a) p = - D v a p := by simp [D,fderiv_neg]

theorem D_one (v p : Coord) : D v 1 p = 0 := by simp [D]

theorem D_mul (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D v (a * b) p = a p * D v b p + b p * D v a p := by
  simp [D,fderiv_mul ha hb]

theorem D_div (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hn : b p ≠ 0) :
    D v (a / b) p = (D v a p * b p - a p * D v b p) / (b p)^2 := by
  have h := (D_line ha v).div (D_line hb v) (by simpa)
  have hd : DifferentiableAt ℝ (a / b) p := by
    rw [div_eq_mul_inv]
    exact ha.mul (hb.inv hn)
  simpa [D] using (D_line hd v).unique h

end Berry
end Kitaev
