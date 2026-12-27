module

public import Chiral.MeanTail

/-!
# Controlling a product of noncommuting small unitaries without losing spatial orders
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FinalStep
open Paths Shell Frequency Iteration Thermal
open scoped MatrixOrder

open Scale
variable {L : ℕ} [NeZero L] {p q : Cell L} {B N n j k l s : ℕ}
variable {H K D A X Y P Q R U V : Obs L} {F G : Frame (Space L)}
variable {a b c e f g m r t u v w ε δ : ℝ}

open NormedSpace

structure Moves (U : Obs L) (B n : ℕ) (b t : ℝ) : Prop where
  unit : U ∈ unitary (Obs L)
  bound : ∀ {p : Cell L} {s : ℕ} {X : Obs L} {a : ℝ}, Watches p B s n X a →
    Watches p B s n (dress (star U) X) (a*Real.exp (rowPrice n * B^2*b*t))

theorem Moves.start (L B n : ℕ) [NeZero L] (b : ℝ) : Moves (1:Obs L) B n b 0 := by
  refine ⟨OneMemClass.one_mem _,?_⟩
  intro p s X a h
  simpa only [dress,star_one,one_mul,mul_one,mul_zero,Real.exp_zero] using h

theorem Moves.next (h : Moves U B n b t) (hB : 0 < B) (hv : star V = -V)
    (hs : Scale.Small B (n+6) V b) (hu : 0 ≤ u) :
    Moves (exp (u • V)*U) B n b (t+u) := by
  refine ⟨Submonoid.mul_mem _ (exp_unit hv _) h.unit,?_⟩
  intro p s X a hx
  have hh := hx.fixed hB hv hs u
  rw [abs_of_nonneg hu,flow_dress hv] at hh
  rw [star_mul,show dress (star U*star (exp (u • V))) X =
      dress (star U) (dress (star (exp (u • V))) X) by simp only [dress,star_mul,mul_assoc]]
  have he := h.bound hh
  rw [mul_assoc a,← Real.exp_add,← mul_add,add_comm u t] at he
  exact he

theorem Moves.reach (h : Moves U B (n+4) b t) (hB : 0 < B) (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hw : watchPrice n ≤ c) (hb : B^2*b*t ≤ 1) :
    Reach (dress (star U)) n (c*B) := by
  have ht := star_unit h.unit
  refine Reach.from_watch hn hB hc hw (Reach.dress_iso ht) (norm_dress ht) ?_
  intro p s X hx
  apply (h.bound (Watches.ball hx _ _)).mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb (rowPrice_nn (n+4))])

theorem Moves.localized (h : Moves U B (12+k+8+4) b t)
    (hs : TailStep 12 k B c v) (hc : (B:ℝ)^2*b ≤ 1) (ht₀ : 0 ≤ t) (ht : t ≤ 1)
    (hx : Envelope p 12 X a B) :
    Envelope p 12 (dress (star U) X) (c*a) v := by
  have h₀ := hs.one
  have hb := (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) B) h₀).trans hs.longer
  have hi := (Nat.cast_nonneg _).trans hb
  have hh : (B:ℝ)^2*b*t ≤ 1 := by
    rcases le_total 0 b with he|he
    · exact (mul_le_of_le_one_right (by positivity) ht).trans hc
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) he) (by assumption)).trans zero_le_one
  have he := h.reach hs.pos (by omega) h₀ hs.short hh
  exact (he.cut (by positivity) hs.longer hs.slack
    (hx.mono (by positivity) le_rfl hb)).mono hi (mul_le_mul_of_nonneg_right hs.cut hx.nn) le_rfl

end FinalStep
end Kitaev
