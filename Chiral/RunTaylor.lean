module

public import Chiral.MixFlow
public import Chiral.PolyChart

/-!
# Short-time propagation bound by a normalized operator polynomial
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound NormedSpace
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A V : Op n} {k m : ℕ} {t : ℝ}

def phaseCoef (t : ℝ) (j : ℕ) := ((t:ℂ)*Complex.I)^j / j.factorial

theorem exp_dress (hu : V ∈ unitary (Op n)) (A : Op n) :
    exp (dress V A) = dress V (exp A) :=
  Matrix.exp_units_conj (⟨V,star V,hu.2,hu.1⟩ : (Op n)ˣ) A

omit [DecidableEq n] in
theorem exp_diagonal_apply (v : n → ℂ) (i : n) : (exp v) i = Complex.exp (v i) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (Pi.evalRingHom _ i) (continuous_apply _) v

theorem Chart.run_basis (c : Chart A) (t : ℝ) :
    dress (star c.U) (phaseRun A t) = diagonal (fun i => Frequency.osc (c.v i) t) := by
  have he : dress (star c.U) A = rd c.v := by
    have ht := congrArg (dress (star c.U)) c.eq
    rwa [dress_cancel' c.ok] at ht
  rw [phaseRun,flow,← exp_dress (star_unit c.ok),dress_smul,dress_smul,he,rd,← diagonal_smul,
    ← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [exp_diagonal_apply,Pi.smul_apply,Pi.smul_apply,Frequency.osc,Complex.ofReal_mul,
    ← Complex.coe_smul,smul_eq_mul,smul_eq_mul]
  congr 1
  ring

theorem phaseRun_approx (ha : star A = A) (hb : ‖A‖ ≤ 1) (ht : |t| ≤ 2)
    (hm : 60 ≤ m) (hk : k ≤ m) :
    ‖phaseRun A t - polyOp (phaseCoef t) m A‖ ≤ 2*(60/(m:ℝ))^k := by
  let c := chart ha
  rw [← norm_dress (star_unit c.ok),dress_sub,c.run_basis,c.poly_basis,diagonal_sub,
    l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hv : (60:ℝ) ≤ m := by exact_mod_cast hm
  apply (phase_short (m := m) (k := k) (s := t) (x := c.v i) (by omega) hk
    (by linarith [(c.eval_abs i).trans hb]) (by linarith)).trans
  gcongr
  linarith

theorem phaseCoef_sum (ht : |t| ≤ 2) (m : ℕ) :
    ∑ j ∈ Finset.range m, ‖phaseCoef t j‖ ≤ 9 := by
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  apply le_trans _ ((Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) m).trans he)
  apply Finset.sum_le_sum
  intro j _
  rw [phaseCoef,norm_div,norm_pow,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  gcongr

end Shell
end Kitaev
