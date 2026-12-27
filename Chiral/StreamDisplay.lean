module

public import Chiral.StreamTail

/-!
# Norm limits in the physical spin representation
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

/-- Contractivity is tested only on the chosen cofinal sequence of physical
matrices. We prove this property from the cyclic endpoint state. -/
structure Display {Q : Input} (T : Tower Q) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Expr → E →L[ℂ] E) : Prop where
  one : π .one = 1
  zero : π Expr.zero = 0
  mul : ∀ X Y, π (.mul X Y) = π X * π Y
  neg : ∀ X, π (.scale (-1) X) = -π X
  adj : ∀ X, π X.adj = star (π X)
  bound : ∀ {X Y : Expr} {b : ℝ}, (∀ᶠ n in cofinal,
    ‖X.eval (T.view n) - Y.eval (T.view n)‖ ≤ b) → ‖π X - π Y‖ ≤ b

def Realizes (π : Expr → E →L[ℂ] E) (A : Stream T) (V : E →L[ℂ] E) :=
  ∀ ε : ℝ, 0 < ε → ∃ X : Expr, ‖V - π X‖ ≤ ε ∧
    ∀ᶠ n in cofinal, ‖A n - X.eval (T.view n)‖ ≤ ε

theorem local_dist (h : Display T π) (hc : ∀ᶠ n in cofinal,
    ‖A n - X.eval (T.view n)‖ ≤ b) (hd : ∀ᶠ n in cofinal, ‖A n - Y.eval (T.view n)‖ ≤ c) :
    ‖π X - π Y‖ ≤ b+c := by
  apply h.bound
  filter_upwards [hc,hd] with n hx hy
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A n) _).trans
  rw [norm_sub_rev _ (A n)]
  exact add_le_add hx hy

theorem from_local (h : Display T π) (ha : Approx A) : ∃ V, Realizes π A V := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose X hX using fun n => ha (d n) (by unfold d; positivity)
  have hc : CauchySeq (fun n => π (X n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually_lt_const (half_pos hε))
    refine ⟨N,?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    exact (local_dist h (hX i) (hX j)).trans_lt
      ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
  obtain ⟨V,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨V,?_⟩
  intro ε hε
  obtain ⟨j,hj,hu⟩ := ((hd.eventually_le_const hε).and (Metric.tendsto_nhds.mp hv ε hε)).exists
  refine ⟨X j,?_,(hX j).mono fun _ hn => hn.trans hj⟩
  rw [norm_sub_rev,← dist_eq_norm]
  exact hu.le

end BulkCAR
end Kitaev
