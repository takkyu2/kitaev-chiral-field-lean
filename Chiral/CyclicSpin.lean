module

public import Chiral.WholeLift
public import Chiral.SpinRepresentation

/-!
# Norm control in any cyclic spin representation of the periodic state
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology WeakSpin SpinLimit PlaneSpin
open scoped MatrixOrder

variable {Q : Input} {b c : ℝ} {s r : ℕ} {T : Tower Q}
variable {A B : Stream T} {X Y : Expr}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {π : Expr → E →L[ℂ] E} {V W : E →L[ℂ] E} {Ω : E}

theorem measured (h : CyclicSpin Q π Ω) (T : Tower Q) : Measured T π Ω :=
  fun X => (h.2.2.1 X).comp T.converges

theorem gram_stream (h : CyclicSpin Q π Ω) (T : Tower Q) (Y : Expr) :
    Tendsto (fun n => (meas (Y.adj.mul Y) (T.sample n)).re) cofinal (𝓝 (‖π Y Ω‖^2)) := by
  have ht := (Complex.continuous_re.tendsto _).comp (measured h T (Y.adj.mul Y))
  obtain ⟨_,_,_,_,_,hm,_,_,ha⟩ := h
  rw [hm,ha,mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K] at ht
  simpa [Function.comp_def,← Complex.ofReal_pow] using ht

theorem contractive (h : CyclicSpin Q π Ω)
    (hh : ∀ᶠ n in cofinal, ‖X.eval (T.view n)‖ ≤ b) :
    ‖π X‖ ≤ b := by
  obtain ⟨n,hn⟩ := hh.exists
  have hb := (norm_nonneg _).trans hn
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro u
  refine h.2.1.induction_on (p := fun v => ‖π X v‖ ≤ b * ‖v‖) u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro Y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← mul_apply_eq_comp,← h.2.2.2.2.2.1]
  apply le_of_tendsto_of_tendsto (gram_stream h T (X.mul Y)) ((gram_stream h T Y).const_mul _)
  filter_upwards [hh] with n hn
  exact GNS.gram_product (B := Y.eval (T.view n)) (T.sample n).state.1 hn

theorem display (h : CyclicSpin Q π Ω) (T : Tower Q) : Display T π := by
  have ⟨_,_,_,_,h₁,hm,hp,hs,ha⟩ := h
  refine ⟨h₁,?_,hm,?_,ha,?_⟩
  · rw [Expr.zero,hs,zero_smul]
  · intro X; rw [hs,neg_one_smul]
  intro X Y b hb
  have hh : ∀ᶠ n in cofinal, ‖(X.sub Y).eval (T.view n)‖ ≤ b := by
    simpa only [Expr.eval_sub] using hb
  have ht := contractive h hh
  rwa [Expr.sub,hp,hs,neg_one_smul,← sub_eq_add_neg] at ht

end BulkCAR
end Kitaev
