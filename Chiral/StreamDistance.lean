module

public import Chiral.StreamDisplay

/-!
# Contractivity and arbitrary inverse powers of the support radius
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

theorem Realizes.compare (h : Display T π) (ha : Realizes π A V) (hb : Realizes π B W)
    (hd : ∀ᶠ n in cofinal, ‖A n - B n‖ ≤ b) : ‖V-W‖ ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨X,hX,hx⟩ := ha _ he
  obtain ⟨Y,hY,hy⟩ := hb _ he
  have hc : ‖π X - π Y‖ ≤ ε/4 + (b + ε/4) := by
    apply h.bound
    filter_upwards [hd,hx,hy] with n hn hu hv
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A n) _).trans
    rw [norm_sub_rev _ (A n)]
    exact add_le_add hu ((norm_sub_le_norm_sub_add_norm_sub _ (B n) _).trans (add_le_add hn hv))
  rw [norm_sub_rev W] at hY
  apply (norm_sub_le_norm_sub_add_norm_sub _ (π X) _).trans
  apply (add_le_add hX ((norm_sub_le_norm_sub_add_norm_sub _ (π Y) _).trans
    (add_le_add hc hY))).trans_eq
  ring

theorem Realizes.unique (h : Display T π) (ha : Realizes π A V) (hb : Realizes π B W)
    (he : ∀ᶠ n in cofinal, A n = B n) : V = W := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact Realizes.compare h ha hb (he.mono fun _ hh => by rw [hh,sub_self,norm_zero])

omit [CompleteSpace E] in
theorem at_expression (T : Tower Q) (π : Expr → E →L[ℂ] E) (X : Expr) :
    Realizes π (T := T) (fun n => X.eval (T.view n)) (π X) := by
  intro ε hε
  exact ⟨X,by simpa using hε.le,Eventually.of_forall (fun _ => by simpa using hε.le)⟩

theorem Realizes.tail (h : Display T π) (ha : Realizes π A V) {d : ℕ → ℝ}
    (ht : BoundedTail A s d) (r : ℕ) :
    ∃ X : Expr, X.span ≤ s+r ∧ ∀ p : ℕ,
      ‖V-π X‖ * ((r:ℝ)+1)^p ≤ 2*d p*((s:ℝ)+1)^4 := by
  obtain ⟨X,hX,hf⟩ := ht r
  refine ⟨X,hX,?_⟩
  intro p
  rw [← le_div_iff₀ (by positivity : 0 < ((r:ℝ)+1)^p)]
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Realizes.compare h ha (at_expression T π X) (hf p ε hε)

end BulkCAR
end Kitaev
