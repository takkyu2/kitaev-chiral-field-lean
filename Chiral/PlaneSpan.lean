module

public import Chiral.PlanePacket

/-!
# Finite linear combinations of words on the vacuum, with a degree and cost
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

def Q (p : Point) := p.Q

theorem qvac (p : Point) : T p * Q p = 0 :=
  ((vacuum_iff p.hs p.even p.flat p.period p.vac).mp p.vac.1.isIdempotentElem.eq).2

theorem qsector (p : Point) : P p * Q p = Q p :=
  ((vacuum_iff p.hs p.even p.flat p.period p.vac).mp p.vac.1.isIdempotentElem.eq).1

theorem qnorm (p : Point) : ‖Q p‖ ≤ 1 := Swap.proj_norm p.vac.1

theorem qmean (p : Point) : Q p * R p = R p := by
  rw [Q,R,averageState,Matrix.mul_smul,p.vac.1.isIdempotentElem.eq]

inductive Span : ℕ → Field → ℝ → Prop
  | vac : Span 0 Q 1
  | pad {n X r} : Span n X r → Span (n+1) X r
  | cons {n X r} (q : Token) : Span n X r → Span (n+1) (letter q * X) r
  | add {n X Y r s} : Span n X r → Span n Y s → Span n (X+Y) (r+s)
  | scale {n X r} (z : ℂ) : Span n X r → Span n (z • X) (‖z‖*r)
  | widen {n X r s} : Span n X r → r ≤ s → Span n X s

variable {n m : ℕ} {X Y : Field} {r s : ℝ}

theorem Span.raise (h : Span n X r) (hn : n ≤ m) : Span m X r := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.pad

theorem Span.nonneg (h : Span n X r) : 0 ≤ r := by
  induction h with
  | vac => exact zero_le_one
  | pad _ ih | cons _ _ ih => exact ih
  | add _ _ ih ik => exact add_nonneg ih ik
  | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | widen _ ht ih => exact ih.trans ht

theorem Span.bound (h : Span n X r) (p : Point) : ‖X p‖ ≤ r := by
  induction h with
  | vac => exact qnorm p
  | pad _ ih => exact ih
  | cons q _ ih => exact Col.mul_unit (letter_norm q p) ih
  | add _ _ ih ik => exact (norm_add_le _ _).trans (add_le_add ih ik)
  | scale z _ ih =>
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg z)
  | widen _ ht ih => exact ih.trans ht

theorem span_zero (n : ℕ) : Span n 0 0 := by
  simpa using (Span.scale 0 Span.vac).raise (Nat.zero_le n)

theorem letter_comm (q : Token) : T * letter q = slope q • letter (up q) + letter q * T := by
  funext p
  exact sub_eq_iff_eq_add.mp (letter_action q p)

theorem norm_slope (q : Token) : ‖slope q‖ = 6 := by unfold slope; split <;> norm_num

end Plane

end Defect
end Kitaev
