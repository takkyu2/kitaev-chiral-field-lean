module

public import Chiral.ThreeColor

/-!
# Explicit integer-valued coordinates on all three arms of every star
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana Coupled
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L : ℕ} [NeZero L] {i j : Site L} {r : Cell L} {a : Axis} {e : ℝ}
variable {U : Site L → Op d} {C : Op d} {f k : Site L → ℝ}

omit [NeZero L] in
theorem probe_local (u : ZMod L →+* ZMod 3) (i : Site L) (a : Axis) (b : Bool) :
    signAt i * (probe u i b (nbr i a):ℂ) = (if b then y else x) a := by
  obtain ⟨p,c⟩ := i
  cases c <;> cases b <;> fin_cases a <;>
    norm_num [signAt,probe,pattern,nbr,paint_add,paint_sub,paint_offset,polar,tone,x,y,
      sub_sub_cancel_left,show (1:ZMod 3) ≠ -1 by decide,show (-1:ZMod 3) ≠ 1 by decide]

omit [NeZero L] in
theorem probe_center (u : ZMod L →+* ZMod 3) (i : Site L) (b : Bool) :
    probe u i b i = 0 := by
  cases i with | mk p c => cases c <;> simp [probe,pattern]

omit [NeZero L] in
theorem anchor_center (u : ZMod L →+* ZMod 3) (i : Site L) :
    anchor u i i = 0 := by simp [anchor,pattern,tone]

omit [NeZero L] in
theorem anchor_spoke (u : ZMod L →+* ZMod 3) (i : Site L) (a : Axis) :
    anchor u i (nbr i a) = 0 := by
  cases i with | mk p c => cases c <;> simp [anchor,pattern,nbr]

omit [NeZero L] in
theorem probe_orth (u : ZMod L →+* ZMod 3) (i j : Site L) (b : Bool) :
    anchor u i j * probe u i b j = 0 := by
  obtain ⟨p,c⟩ := i
  obtain ⟨q,d⟩ := j
  cases c <;> cases d <;> simp [anchor,probe,pattern]

def Silent (i : Site L) (f : Site L → ℝ) :=
  Null f ∧ (∑ j, (f j)^2 = 1) ∧ f i = 0 ∧ ∀ a, f (nbr i a) = 0

def Drive (i : Site L) (f k : Site L → ℝ) (u : Axis → ℂ) :=
  Null k ∧ k i = 0 ∧ (∀ j, f j * k j = 0) ∧ ∀ a, signAt i * (k (nbr i a):ℂ) = u a

theorem three_modes (hL : 3 ∣ L) (i : Site L) :
    ∃ f k l, Silent i f ∧ Drive i f k x ∧ Drive i f l y := by
  let u := ZMod.castHom hL (ZMod 3)
  obtain ⟨t,-,ht⟩ := normalizer (anchor_nonzero u i)
  have hf : Silent i (t • anchor u i) := by
    refine ⟨(anchor_null u i).scale _,ht,?_,fun a => ?_⟩
    · simp only [Pi.smul_apply,anchor_center,smul_zero]
    simp only [Pi.smul_apply,anchor_spoke,smul_zero]
  have hd (b : Bool) : Drive i (t • anchor u i) (probe u i b) (if b then y else x) := by
    refine ⟨probe_null _ _ _,probe_center _ _ _,fun j => ?_,fun a => probe_local _ _ _ _⟩
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc,probe_orth,mul_zero]
  exact ⟨_,_,_,hf,hd false,hd true⟩

end Wick
end Kitaev
