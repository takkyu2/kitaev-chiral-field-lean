module

public import Chiral.StreamUnit
public import Chiral.MainStatement

/-!
# Transport of the entire even word and its state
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

variable {D : Label → Stream T} {F : Label → E →L[ℂ] E}

theorem realize_word (h : Display T π) (hD : ∀ i, Contraction (D i))
    (hy : ∀ i, Realizes π (D i) (F i)) (l : List Label) :
    Contraction (T := T) (fun n => evenWord (fun i => D i n) l) ∧
    Realizes π (T := T) (fun n => evenWord (fun i => D i n) l) (evenWord F l) := by
  match l with
  | [] =>
    simp only [evenWord]
    exact ⟨Eventually.of_forall (fun _ => norm_one.le),h.one_real⟩
  | [_] =>
    simp only [evenWord]
    exact ⟨Eventually.of_forall (fun _ => by simp),h.zero_real⟩
  | i::j::l =>
    obtain ⟨hu,hv⟩ := realize_word h hD hy l
    have ha := (hD i).star.mul (hD j)
    have hb := Realizes.mul h (Realizes.adjoint h (hy i)) (hy j) (hD i).star (hD j)
    simp only [evenWord]
    exact ⟨ha.mul hu,Realizes.mul h hb hv ha hu⟩

def Measured (T : Tower Q) (π : Expr → E →L[ℂ] E) (Ω : E) : Prop :=
  ∀ X : Expr, Tendsto (fun n => meas X (T.sample n)) cofinal (𝓝 (inner ℂ Ω (π X Ω)))

omit [CompleteSpace E] in
theorem Realizes.expect (he : Measured T π Ω) (ho : ‖Ω‖ = 1)
    (ha : Realizes π A V) :
    Tendsto (fun n => mean (T.sample n).R (A n)) cofinal (𝓝 (inner ℂ Ω (V Ω))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨X,hx,hh⟩ := ha _ hp
  have hv : ‖inner ℂ Ω (π X Ω) - inner ℂ Ω (V Ω)‖ ≤ ε/3 := by
    rw [norm_sub_rev,← inner_sub_right,← sub_apply]
    apply (norm_inner_le_norm _ _).trans
    rw [ho,one_mul]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rwa [ho,mul_one]
  filter_upwards [hh,Metric.tendsto_nhds.mp (he X) _ hp] with n hn hm
  rw [dist_eq_norm] at hm ⊢
  have hd : ‖mean (T.sample n).R (A n) - meas X (T.sample n)‖ ≤ ε/3 := by
    rw [meas,← mean_sub]
    exact (norm_mean_le (T.sample n).state.1 _).trans hn
  apply (norm_sub_le_norm_sub_add_norm_sub _ (meas X (T.sample n)) _).trans_lt
  apply (add_le_add hd (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ Ω (π X Ω)) _)).trans_lt
  linarith only [hm,hv]

end BulkCAR
end Kitaev
