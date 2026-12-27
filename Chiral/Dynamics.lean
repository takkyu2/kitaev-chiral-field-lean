module

public import Chiral.Wave

/-!
# Time evolution on degenerate spectral blocks
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

theorem osc_deriv (x u : ℝ) :
    HasDerivAt (osc x) (osc x u * ((x:ℂ) * Complex.I)) u := by
  have he := ((((hasDerivAt_id' u).mul_const x).ofReal_comp).mul_const Complex.I).cexp
  rw [one_mul] at he
  exact he

theorem osc_zero (x : ℝ) : osc x 0 = 1 := by simp [osc]

theorem osc_cancel (x u : ℝ) : osc x u * osc (-x) u = 1 := by
  rw [osc,osc,← Complex.exp_add,mul_neg,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]

theorem osc_cont (x : ℝ) : Continuous (osc x) := continuous_iff_continuousAt.mpr
  fun t => (osc_deriv x t).continuousAt

variable {d : Type} [Fintype d] [DecidableEq d] {A X Y : Op d} {s t : ℝ}

def evolve (A : Op d) (u : ℝ) := flow ((-Complex.I) • A) u

theorem skew_time (ha : A.IsHermitian) : star ((-Complex.I) • A) = -((-Complex.I) • A) := by
  rw [star_smul,show star A = A from ha,star_neg,Complex.star_def,Complex.conj_I,neg_smul,neg_smul]

theorem evolve_norm (ha : A.IsHermitian) (u : ℝ) (V : Op d) : ‖evolve A u V‖ = ‖V‖ :=
  flow_norm (skew_time ha) _ _

theorem evolve_cont (A V : Op d) : Continuous (fun t => evolve A t V) := flow_cont _ _

theorem evolve_deriv (A V : Op d) (u : ℝ) :
    HasDerivAt (fun t => evolve A t V) (Complex.I • bracket A (evolve A u V)) u := by
  let U := (-Complex.I) • A
  have he := ((hasDerivAt_exp_smul_const' (-U) u).mul_const V).mul
    (hasDerivAt_exp_smul_const U u)
  convert he using 1
  · rfl
  simp only [evolve,flow,U,bracket,smul_add,neg_smul,neg_neg,mul_neg,Matrix.smul_mul,
    Matrix.mul_smul,mul_assoc,sub_eq_add_neg]
  simp only [smul_neg]

theorem evolve_block (hx : X * A = s • X) (hy : A * Y = t • Y) (V : Op d) (u : ℝ) :
    X * evolve A u V * Y = osc (s-t) u • (X * V * Y) := by
  let f := fun z => osc (-(s-t)) z • (X * evolve A z V * Y)
  have hf (z : ℝ) : HasDerivAt f 0 z := by
    have he := (osc_deriv (-(s-t)) z).smul (((evolve_deriv A V z).const_mul X).mul_const Y)
    convert he using 1
    simp only [Matrix.mul_smul,Matrix.smul_mul,bracket_at hx hy,← Complex.coe_smul,smul_smul,
      Complex.ofReal_neg,mul_neg,neg_mul,neg_smul]
    module
  have he := is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt)
    (fun z => (hf z).deriv) u 0
  have hz : f 0 = X * V * Y := by simp only [f,osc_zero,one_smul,evolve,flow_zero]
  have hv := congrArg (osc (s-t) u • ·) (he.trans hz)
  unfold f at hv
  rwa [smul_smul,osc_cancel,one_smul] at hv

end Frequency
end Kitaev
