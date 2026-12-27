module

public import Chiral.BellGenerator

/-!
# Norm bounds on the Gaussian generator and its image under any linear test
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

theorem exp_abs (x : ℝ) : |x| ≤ exp |x| := by linarith [add_one_le_exp |x|]

theorem anti_int (hh : H.IsHermitian) (ha : 0 < a) (V : Op d) :
    Integrable (fun t => (bell a t:ℂ) • timeAnti H V t) := by
  have hi := (bell_int (show 0 < a/4 by positivity)).mul_const
    (exp (2 * dual a * 1^2-0) * ‖V‖)
  have hc : Continuous (fun t => (bell a t:ℂ) • timeAnti H V t) :=
    (Complex.continuous_ofReal.comp (bell_cont _)).smul (timeAnti_cont _ _)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (bell_pos _ _).le]
  apply (mul_le_mul_of_nonneg_left (timeAnti_le hh V t) (bell_pos a t).le).trans
  rw [mul_comm ‖V‖,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (radial_bound ha 1 0 t)
  simpa using mul_le_mul_of_nonneg_left (exp_abs t) (bell_pos a t).le

theorem drift_time (hh : H.IsHermitian) (hf : Diagonalizes H F) (ha : 0 < a) (V : Op d) :
    mass a • drift H F (dual a) V = ∫ t, (bell a t:ℂ) • timeAnti H V t := by
  apply by_blocks F
  intro i j
  rw [Matrix.mul_smul,Matrix.smul_mul,drift,
    sandwich hh hf (block_r hh hf i) (block_l hf j),
    sandwich_integral _ _ (anti_int hh ha V)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,timeAnti_block (block_r hh hf i) (block_l hf j),
    smul_smul,integral_smul_const,prim_integral ha]
  rw [Complex.coe_smul]

theorem drift_light (hh : H.IsHermitian) (hf : Diagonalizes H F) (hb : 0 < b)
    (G : Op d →L[ℂ] Op d) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (h : ∀ t, ‖G (evolve H t A)‖ ≤ s * exp (v*|t|-r)) :
    ‖G (drift H F b A)‖ ≤ 2*s * exp (2*b*(v+1)^2-r) := by
  have ha := dual_pos hb
  have he := drift_time hh hf ha A
  rw [dual_dual hb] at he
  apply (mul_le_mul_iff_right₀ (mass_pos ha)).mp
  rw [← Real.norm_of_nonneg (mass_pos ha).le,← norm_smul,← G.map_smul_of_tower,
    he,← G.integral_comp_comm (anti_int hh ha A)]
  have hh₁ (u : ℝ) : ‖G (timeAnti H A u)‖ ≤ s * exp ((v+1)*|u|-r) := by
    rw [timeAnti,map_smul,← G.intervalIntegral_comp_comm ((evolve_cont H A).intervalIntegrable _ _),
      norm_smul,Complex.norm_I,one_mul]
    have hh₂ (x : ℝ) (hx : x ∈ Set.uIoc 0 u) : ‖G (evolve H x A)‖ ≤ s * exp (v*|u|-r) := by
      have hu : |x| ≤ |u| := by
        rw [Set.mem_uIoc] at hx
        rcases hx with ⟨hx,ht⟩|⟨hx,ht⟩
        · rwa [abs_of_pos hx,abs_of_pos (hx.trans_le ht)]
        rw [abs_of_nonpos ht,abs_of_nonpos (hx.le.trans ht),neg_le_neg_iff]; exact hx.le
      apply (h x).trans
      gcongr
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hh₂).trans
    rw [sub_zero,show (v+1)*|u|-r = (v*|u|-r)+|u| by ring,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_abs _) (by positivity)
  have hx := integral_light (f := fun t => G ((bell (dual b) t:ℂ) • timeAnti H A t))
    (v := v+1) (r := r) ha hs (by
      intro x
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (bell_pos _ _).le]
      exact mul_le_mul_of_nonneg_left (hh₁ x) (bell_pos _ _).le)
  rw [dual_dual hb] at hx
  simpa only [Real.norm_of_nonneg (mass_pos ha).le] using hx

theorem drift_le (hh : H.IsHermitian) (hf : Diagonalizes H F) (hb : 0 < b) (A : Op d) :
    ‖drift H F b A‖ ≤ 2*‖A‖*exp (2*b) := by
  simpa using drift_light (A := A) (r := 0) hh hf hb (ContinuousLinearMap.id ℂ _)
    (show (0:ℝ) ≤ 0 from le_rfl) (norm_nonneg A) (by intro t; simp [evolve_norm hh])

end Thermal
end Kitaev
