module

public import Chiral.PlaneSpan

/-!
# Degree-preserving action of the kinetic operator on vacuum words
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

variable {n : ℕ} {X : Field} {r : ℝ}

theorem Span.derivative (h : Span n X r) : Span n (T*X) (6*n*r) := by
  induction h with
  | vac =>
    rw [show T*Q = 0 from funext qvac,Nat.cast_zero,mul_zero,zero_mul]
    exact span_zero _
  | @pad n X r h ih =>
    refine ih.pad.widen ?_
    rw [Nat.cast_succ]
    linarith only [h.nonneg]
  | @cons n X r q h ih =>
    rw [← mul_assoc,letter_comm,add_mul,smul_mul_assoc,mul_assoc]
    have he := (Span.scale (slope q) (h.cons (up q))).add (ih.cons q)
    rw [norm_slope] at he
    exact he.widen (by push_cast; linarith)
  | add _ _ ih ik =>
    rw [mul_add,mul_add]
    exact ih.add ik
  | scale z _ ih =>
    rw [mul_smul_comm]
    exact (ih.scale z).widen (by linarith)
  | @widen n X r s _ hs ih =>
    exact ih.widen (mul_le_mul_of_nonneg_left hs (by positivity))

theorem letter_fixed (p : Point) (q : Token) : Commute (letter q p) (P p) := by
  have he : Commute (makeOp q.2 p) (P p) := (modes p).fixed_make _
  rw [letter]
  split
  · have hh := congrArg star he.symm.eq
    rw [star_mul,star_mul,(system p).proj.isSelfAdjoint.star_eq] at hh
    exact hh
  exact he

theorem Span.sector (h : Span n X r) : P*X = X := by
  induction h with
  | vac => exact funext qsector
  | pad _ ih | widen _ _ ih => exact ih
  | cons q _ ih =>
    have hs : P*letter q = letter q*P := funext fun p => (letter_fixed p q).symm.eq
    rw [← mul_assoc,hs,mul_assoc,ih]
  | add _ _ ih ik => rw [mul_add,ih,ik]
  | scale z _ ih => rw [mul_smul_comm,ih]

end Plane

end Defect
end Kitaev
