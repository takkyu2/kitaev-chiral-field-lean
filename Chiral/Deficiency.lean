module

public import Chiral.EulerEnergy

/-!
# No deficiency vectors from a uniform radius of analytic vectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

theorem deficiency_bound (h : SkewDiagonal j T) (hc : 0 ≤ C) (hb : SeriesBound j T C)
    (hf : ∀ x, inner ℂ f (j (T x)) = inner ℂ f (j x)) (x : A)
    (ht : 0 ≤ t) (hl : t*C ≤ 1/2) :
    (1+t)*‖inner ℂ f (j x)‖ ≤ ‖f‖*‖j x‖ := by
  obtain ⟨a,ha,hx⟩ := hb (T x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow ‖f‖]
  have htend := (tendsto_const_div_atTop_nhds_zero_nat (t^2*(2*a)^2)).const_add (‖j x‖^2)
  rw [add_zero] at htend
  apply ge_of_tendsto (htend.const_mul (‖f‖^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ t/(n:ℝ) := by positivity
  have he : (n:ℝ)*(t/n) = t := by field_simp
  have hv := euler_compare hf x hs n
  rw [he] at hv
  apply (pow_le_pow_left₀ (by positivity) hv 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (euler_bound h hc ha hx hs (show (n:ℝ)*(t/n)*C ≤ 1/2 by rwa [he])).trans_eq
  field_simp

theorem deficiency_zero (hd : DenseRange j) (h : SkewDiagonal j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C)
    (hf : ∀ x, inner ℂ f (j (T x)) = inner ℂ f (j x)) : f = 0 := by
  let t := 1/(2*(C+1))
  have ht : 0 < t := by unfold t; positivity
  have hl : t*C ≤ 1/2 := by unfold t; field_simp; linarith
  have hu : (1+t)*‖inner ℂ f f‖ ≤ ‖f‖*‖f‖ :=
    hd.induction_on (p := fun y => (1+t)*‖inner ℂ f y‖ ≤ ‖f‖*‖y‖) f
      (isClosed_le (by fun_prop) (by fun_prop)) (fun x => deficiency_bound h hc hb hf x ht.le hl)
  rw [inner_self_eq_norm_sq_to_K] at hu
  simp at hu
  by_contra hn
  nlinarith [mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))]

end AnalyticCore
end Kitaev
