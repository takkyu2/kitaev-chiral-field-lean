module

public import Chiral.StreamDistance

/-!
# Passing products and adjoints through the same norm approximation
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

theorem Display.one_real (h : Display T π) : Realizes π (fun _ => 1 : Stream T) 1 :=
  h.one ▸ at_expression T π .one

theorem Display.zero_real (h : Display T π) : Realizes π (fun _ => 0 : Stream T) 0 := by
  have hv := at_expression T π Expr.zero
  rw [h.zero] at hv
  simpa only [Expr.zero,Expr.eval,zero_smul] using hv

theorem Realizes.norm_le (h : Display T π) (ha : Realizes π A V)
    (hb : ∀ᶠ n in cofinal, ‖A n‖ ≤ b) : ‖V‖ ≤ b := by
  simpa only [sub_zero] using Realizes.compare h ha h.zero_real
    (b := b) (hb.mono fun n hn => by simpa only [sub_zero] using hn)

theorem Realizes.neg (h : Display T π) (ha : Realizes π A V) :
    Realizes π (T := T) (fun n => -A n) (-V) := by
  intro ε hε
  obtain ⟨X,hx,hh⟩ := ha ε hε
  refine ⟨.scale (-1) X,by rwa [h.neg,neg_sub_neg,norm_sub_rev],?_⟩
  filter_upwards [hh] with n hn
  rwa [Expr.eval,neg_one_smul,neg_sub_neg,norm_sub_rev]

theorem Realizes.adjoint (h : Display T π) (ha : Realizes π A V) :
    Realizes π (T := T) (fun n => star (A n)) (star V) := by
  intro ε hε
  obtain ⟨X,hx,hh⟩ := ha ε hε
  refine ⟨X.adj,by rwa [h.adj,← star_sub,norm_star],?_⟩
  filter_upwards [hh] with n hn
  rwa [Expr.eval,← star_sub,norm_star]

theorem near_product {D : Type} [NormedRing D] {x y a b : D} {δ : ℝ}
    (hd : δ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ha : ‖x-a‖ ≤ δ) (hb : ‖y-b‖ ≤ δ) :
    ‖x*y-a*b‖ ≤ 3*δ := by
  have hn := (norm_nonneg _).trans hb
  have ht : ‖a‖ ≤ 2 := by linarith [norm_sub_norm_le a x,norm_sub_rev x a]
  rw [show x*y - a*b = (x-a)*y + a*(y-b) by rw [sub_mul,mul_sub]; abel]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul ha hy (norm_nonneg _) hn))
    ((norm_mul_le _ _).trans (mul_le_mul ht hb (norm_nonneg _) (by norm_num)))).trans_eq
      (by ring)

def Contraction (A : Stream T) := ∀ᶠ n in cofinal, ‖A n‖ ≤ 1

theorem Realizes.mul (h : Display T π) (ha : Realizes π A V) (hb : Realizes π B W)
    (hu : Contraction A) (hv : Contraction B) :
    Realizes π (T := T) (fun n => A n * B n) (V*W) := by
  intro ε hε
  let δ := min 1 (ε/3)
  have hd : δ ≤ 1 := min_le_left _ _
  have hp : 0 < δ := lt_min zero_lt_one (by positivity)
  have he : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨X,hx,hX⟩ := ha _ hp
  obtain ⟨Y,hy,hY⟩ := hb _ hp
  refine ⟨.mul X Y,?_,?_⟩
  · rw [h.mul]
    exact (near_product hd (Realizes.norm_le h ha hu) (Realizes.norm_le h hb hv) hx hy).trans he
  filter_upwards [hX,hY,hu,hv] with n hx' hy' hu' hv'
  rw [Expr.eval]
  exact (near_product hd hu' hv' hx' hy').trans he

end BulkCAR
end Kitaev
