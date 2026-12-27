module

public import Chiral.PencilRatio
public import Chiral.FluxCost

/-!
# Integrating the rational witness analytically, including zero-frequency atoms
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Coeff Real MeasureTheory Set FluxBound

def lprod (d : ℤ) (p : Vector) (w : ℝ) :=
  log (prodPoly (w^2) d p) - p.length * log (w^2)

theorem lprod_cons {d : ℤ} (hd : 0 < d) (a : ℤ) (p : Vector) {w : ℝ} (hw : 0 < w) :
    lprod d (a::p) w = modeLog (((a:ℝ)/d)^2) w + lprod d p w := by
  rw [lprod,prod_cons hd,log_mul (by positivity) (prod_pos hd (pow_pos hw 2) p).ne',
    List.length_cons,Nat.cast_add,Nat.cast_one,modeLog,lprod]
  ring

theorem lprod_integral {d : ℤ} (hd : 0 < d) (p : Vector) (hp : nn p = true) :
    IntegrableOn (lprod d p) (Ioi 0) ∧
      (∫ w in Ioi 0, lprod d p w) = π * ((p.sum:ℝ) / d) := by
  induction p with
  | nil =>
    have he : lprod d [] = 0 := by ext; simp [lprod,prod_nil]
    simp [he,IntegrableOn]
  | cons a p ih =>
    simp only [nn,Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨hi,he⟩ := ih hp.2
    obtain ⟨hj,hf⟩ := mode_integral (sq_nonneg ((a:ℝ)/d))
    have hb : EqOn (lprod d (a::p)) (fun w => modeLog (((a:ℝ)/d)^2) w + lprod d p w) (Ioi 0) :=
      fun _ hw => lprod_cons hd a p hw
    refine ⟨(hj.add hi).congr_fun hb.symm measurableSet_Ioi,?_⟩
    have h₁ : 0 ≤ (a:ℝ) := by exact_mod_cast hp.1
    have h₂ : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [setIntegral_congr_fun measurableSet_Ioi hb,integral_add hj hi,hf,he,
      Real.sqrt_sq (by positivity),List.sum_cons,Int.cast_add]
    ring

theorem ratio_log (hL : 29 ≤ L) {w : ℝ} (hw : 0 < w) :
    log (pencilRatio (w^2) (localU L (w^2))) ≤
      lprod scaleD upper w - 2 * lprod scaleD lower w := by
  have hx := pow_pos hw 2
  have hh := prod_pos (by decide : 0 < scaleD) hx
  refine (log_le_log (ratio_pos hx (localU_nn L hx)) (ratio_products hL hx)).trans_eq ?_
  rw [log_div (hh upper).ne' (mul_pos hx (pow_pos (hh lower) 2)).ne',
    log_mul hx.ne' (pow_pos (hh lower) 2).ne',log_pow (prodPoly _ _ lower),
    lprod,lprod,count_nodes,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  ring

variable {d : Type} [Fintype d] [DecidableEq d]

theorem singular_gain (hL : 29 ≤ L) (A B : Op d)
    (h : ∀ w : ℝ, 0 < w → freq B w - freq A w = log (pencilRatio (w^2) (localU L (w^2)))) :
    21904/100000 ≤ sumSingular A - sumSingular B := by
  have hd : 0 < scaleD := by decide
  obtain ⟨hl,el⟩ := lprod_integral hd lower (by decide +kernel)
  obtain ⟨hu,eu⟩ := lprod_integral hd upper (by decide +kernel)
  obtain ⟨ha,ea⟩ := freq_integral A
  obtain ⟨hb,eb⟩ := freq_integral B
  have ht : (∫ w in Ioi 0, freq B w - freq A w) ≤
      ∫ w in Ioi 0, lprod scaleD upper w - 2*lprod scaleD lower w := by
    apply setIntegral_mono_on (hb.sub ha) (hu.sub (hl.integrable.const_mul 2)) measurableSet_Ioi
    intro w hw
    rw [Pi.sub_apply,Pi.sub_apply,h w hw]
    exact ratio_log hL hw
  rw [integral_sub hb ha,integral_sub hu (hl.integrable.const_mul 2),integral_const_mul,
      el,eu,ea,eb] at ht
  have hm : (21904:ℝ) ≤ 2*(lower.sum:ℝ) - (upper.sum:ℝ) := by exact_mod_cast node_margin
  have hs : (scaleD:ℝ) = 100000 := by norm_num [scaleD]
  rw [hs] at ht
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,mul_le_mul_of_nonneg_left hm pi_pos.le]

end Defect
end Kitaev
