module

public import Chiral.StreamPatch
public import Chiral.CutoffMap

/-!
# One local representative for all powers of the transport error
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

open Continuation Propagation

variable {U : Stream T} {d : ℕ → ℝ}

/-- Arbitrarily accurate common local approximations of one operator stream.
The same filter and the same expression are used on the different volumes. -/
def Approx (A : Stream T) :=
  ∀ ε : ℝ, 0 < ε → ∃ X : Expr, ∀ᶠ n in cofinal, ‖A n - X.eval (T.view n)‖ ≤ ε

def BoundedTail (A : Stream T) (s : ℕ) (d : ℕ → ℝ) :=
  ∀ r, ∃ X : Expr, X.span ≤ s+r ∧ ∀ (p : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n in cofinal, ‖A n - X.eval (T.view n)‖ ≤
      2*d p*((s:ℝ)+1)^4/((r:ℝ)+1)^p + ε

theorem BoundedTail.approx (h : BoundedTail A s d) : Approx A := by
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (2*d 1*((s:ℝ)+1)^4/(ε/2))
  have he : 2*d 1*((s:ℝ)+1)^4/((r:ℝ)+1)^1 ≤ ε/2 := by
    rw [pow_one,div_le_iff₀ (by positivity),mul_comm (ε/2)]
    exact ((div_lt_iff₀ (half_pos hε)).mp (hr.trans (lt_add_one _))).le
  obtain ⟨X,_,hx⟩ := h r
  refine ⟨X,?_⟩
  filter_upwards [hx 1 _ (half_pos hε)] with n hn
  exact hn.trans ((add_le_add_left he _).trans_eq (add_halves ε))

theorem transport_tail (hu : ∀ n, U n ∈ unitary (Obs (T.L n)))
    (ht : ∀ n, LocalMap (U n) d) (ha : ∀ n, ‖A n‖ = 1)
    (hs : ∀ᶠ n in cofinal, Local (0,false) s (A n)) :
    BoundedTail (fun n => dress (U n) (A n)) s d := by
  intro r
  let B : Stream T := fun n => dress (U n) (A n)
  let W : Stream T := fun n => Propagation.cut (0,false) (s+r) (B n)
  have hw : Budget W := by
    refine ⟨1,Eventually.of_forall fun n => ?_⟩
    exact (cut_spec (0,false) (s+r) (B n)).2.2.1.trans_eq ((norm_dress (hu n) _).trans (ha n))
  obtain ⟨X,hX,hf⟩ := fixed_patch hw (r := s+r)
    (Eventually.of_forall fun n => (cut_spec (0,false) (s+r) (B n)).1)
  refine ⟨X,hX,?_⟩
  intro p ε hε
  filter_upwards [hs,Tendsto.eventually_le_const hε hf] with n hn hc
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W n) _).trans
  refine add_le_add ?_ hc
  obtain ⟨Y,hy,_,he⟩ := ht n _ _ r p _ hn
  rw [ha n,mul_one] at he
  apply (loss_app hy (B n)).trans
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_assoc (2:ℝ) (d p)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end BulkCAR
end Kitaev
