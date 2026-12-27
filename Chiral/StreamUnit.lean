module

public import Chiral.StreamProduct

/-!
# Clifford relations in operator norm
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

theorem Contraction.star (ha : Contraction A) : Contraction (T := T) (fun n => star (A n)) :=
  ha.mono fun _ hh => by rwa [norm_star]

theorem Contraction.mul (ha : Contraction A) (hb : Contraction B) :
    Contraction (T := T) (fun n => A n * B n) := by
  filter_upwards [ha,hb] with n hu hv
  exact (norm_mul_le _ _).trans ((mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem unit_control (h : ∀ n, A n ∈ unitary (Obs (T.L n))) : Contraction A :=
  Eventually.of_forall fun n => (CStarRing.norm_of_mem_unitary (h n)).le

theorem Realizes.unitary (h : Display T π) (ha : Realizes π A V)
    (hu : ∀ n, A n ∈ unitary (Obs (T.L n))) : V ∈ unitary (E →L[ℂ] E) := by
  have hc := unit_control hu
  have hv := Realizes.adjoint h ha
  exact ⟨Realizes.unique h (Realizes.mul h hv ha hc.star hc) h.one_real
    (Eventually.of_forall fun n => (hu n).1),
    Realizes.unique h (Realizes.mul h ha hv hc hc.star) h.one_real
    (Eventually.of_forall fun n => (hu n).2)⟩

theorem Realizes.skew (h : Display T π) (ha : Realizes π A V) (hb : Realizes π B W)
    (hu : Contraction A) (hv : Contraction B)
    (he : ∀ᶠ n in cofinal, star (A n) * B n = -(star (B n) * A n)) :
    star V * W = -(star W * V) := by
  have h₁ := Realizes.mul h (Realizes.adjoint h ha) hb hu.star hv
  have h₂ := Realizes.mul h (Realizes.adjoint h hb) ha hv.star hu
  exact Realizes.unique h h₁ (Realizes.neg h h₂) he

end BulkCAR
end Kitaev
