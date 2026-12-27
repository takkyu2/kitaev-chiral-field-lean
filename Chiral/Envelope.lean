module

public import Chiral.BallParts

/-!
# A spin localization bound at a prescribed length and order
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q : Cell L} {s r m n j : ℕ}
variable {X Y : Obs L} {u v w a b c : ℝ}

/-- Strength and a single spatial moment. The order can be chosen before the
weak-field and large-volume limits. -/
structure Envelope (p : Cell L) (n : ℕ) (X : Obs L) (a v : ℝ) : Prop where
  norm : ‖X‖ ≤ a
  tail : ∀ r : ℕ, ‖loss (p,false) r X‖ * ((r:ℝ)+1)^n ≤ a*v^n

namespace Envelope

theorem nn (h : Envelope p n X a v) : 0 ≤ a := (norm_nonneg _).trans h.norm

theorem mono (h : Envelope p n X a v) (hv : 0 ≤ v) (ha : a ≤ b) (hu : v ≤ u) :
    Envelope p n X b u :=
  ⟨h.norm.trans ha,fun r => (h.tail _).trans (mul_le_mul ha (pow_le_pow_left₀ hv hu _)
    (by positivity) (h.nn.trans ha))⟩

theorem sharpen (h : Envelope p n X a v) (hv : 0 ≤ v) (hn : m ≤ n) :
    Envelope p m X (2*a) v := by
  have := h.nn
  refine ⟨by linarith [h.norm],fun r => ?_⟩
  rcases le_total ((r:ℝ)+1) v with hr|hr
  · exact mul_le_mul ((loss_le _ _ _).trans (mul_le_mul_of_nonneg_left h.norm (by norm_num)))
      (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)+1)^j)
  rw [mul_assoc,← pow_add]
  apply (h.tail _).trans
  rw [pow_add,← mul_assoc]
  gcongr
  linarith

theorem add (hx : Envelope p n X a v) (hy : Envelope p n Y b v) :
    Envelope p n (X+Y) (a+b) v := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hx.norm hy.norm),fun r => ?_⟩
  rw [map_add]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul,add_mul]
  exact add_le_add (hx.tail _) (hy.tail _)

theorem sub (hx : Envelope p n X a v) (hy : Envelope p n Y b v) :
    Envelope p n (X-Y) (a+b) v := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hx.norm hy.norm),fun r => ?_⟩
  rw [map_sub]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
  rw [add_mul,add_mul]
  exact add_le_add (hx.tail _) (hy.tail _)

theorem smul (h : Envelope p n X a v) (z : ℂ) : Envelope p n (z • X) (‖z‖*a) v := by
  refine ⟨by rw [norm_smul]; gcongr; exact h.norm,fun r => ?_⟩
  rw [map_smul,norm_smul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.tail _) (norm_nonneg _)

theorem zero (p : Cell L) (n : ℕ) (v : ℝ) : Envelope p n 0 0 v := by
  constructor <;> simp

theorem sum {α : Type} {S : Finset α} {f : α → Obs L} {b : α → ℝ}
    (h : ∀ i ∈ S, Envelope p n (f i) (b i) v) :
    Envelope p n (∑ i ∈ S, f i) (∑ i ∈ S, b i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _ _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem ball (h : Local (p,false) s X) (hv : 0 ≤ v) (ha : ‖X‖ ≤ a)
    (ht : 2*‖X‖*(s:ℝ)^n ≤ a*v^n) : Envelope p n X a v := by
  have := (norm_nonneg _).trans ha
  refine ⟨ha,fun r => ?_⟩
  rcases le_or_gt s r with he|he
  · have hy := loss_app (widen h he) X
    rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff] at hy
    rw [hy,norm_zero,zero_mul]; positivity
  exact (mul_le_mul (loss_le _ _ _) (pow_le_pow_left₀ (by positivity)
    (show (r:ℝ)+1 ≤ s by exact_mod_cast he) _) (by positivity) (by positivity)).trans ht

theorem everywhere (p : Cell L) (hv : 0 ≤ v) (ha : ‖X‖ ≤ a)
    (ht : 2*‖X‖*(L:ℝ)^n ≤ a*v^n) : Envelope p n X a v :=
  ball (all_local _ _ le_rfl) hv ha ht

end Envelope

end Scale
end Kitaev
