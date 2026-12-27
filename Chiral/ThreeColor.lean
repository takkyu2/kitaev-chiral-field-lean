module

public import Chiral.DiracWave

/-!
# Period-three waves at both sublattices on all multiples of three
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev


namespace Wick
variable {L : ℕ} [NeZero L]

def paint (u : ZMod L →+* ZMod 3) (p : Cell L) : ZMod 3 := u p.1 - u p.2

def pattern (u : ZMod L →+* ZMod 3) (p : Cell L) (b : Bool) (F : ZMod 3 → ℝ)
    (j : Site L) : ℝ :=
  if j.2 = b then F (paint u j.1 - paint u p) else 0

def triad (F : ZMod 3 → ℝ) := F 1 + F (-1) + F 0 = 0

theorem triad.sum (F : ZMod 3 → ℝ) (h : triad F) (s : ZMod 3) :
    F (s+1) + F (s-1) + F s = 0 := by
  have he : s = 0 ∨ s = 1 ∨ s = -1 := (by decide : ∀ t : ZMod 3, t=0 ∨ t=1 ∨ t= -1) s
  unfold triad at h
  rcases he with rfl|rfl|rfl
  · simpa using h
  · rw [show (1:ZMod 3)+1 = -1 by decide,sub_self]; linarith
  rw [neg_add_cancel,show (-1:ZMod 3)-1 = 1 by decide]; linarith

omit [NeZero L] in
theorem paint_add (u : ZMod L →+* ZMod 3) (p q : Cell L) :
    paint u (p+q) = paint u p + paint u q := by simp [paint]; ring

omit [NeZero L] in
theorem paint_sub (u : ZMod L →+* ZMod 3) (p q : Cell L) :
    paint u (p-q) = paint u p - paint u q := by simp [paint]; ring

omit [NeZero L] in
theorem paint_offset (u : ZMod L →+* ZMod 3) (a : Axis) :
    paint u (offset L a) = ![1,-1,0] a := by fin_cases a <;> simp [paint,offset]

omit [NeZero L] in
theorem pattern_null (u : ZMod L →+* ZMod 3) (p : Cell L) (b : Bool) {F : ZMod 3 → ℝ}
    (h : triad F) : Null (pattern u p b F) := by
  rintro ⟨q,c⟩
  have hh := triad.sum F h (paint u q - paint u p)
  cases c <;> cases b <;> simp [Fin.sum_univ_three,pattern,nbr,paint_add,paint_sub,paint_offset]
  · rw [show paint u q + 1 - paint u p = paint u q - paint u p + 1 by ring,
      show paint u q + -1 - paint u p = paint u q - paint u p - 1 by ring]
    exact hh
  rw [show paint u q - 1 - paint u p = paint u q - paint u p - 1 by ring,
    show paint u q + 1 - paint u p = paint u q - paint u p + 1 by ring,add_comm (F _)]
  exact hh

def polar (b : Bool) : ℝ := if b then -1 else 1
def tone (b : Bool) (t : ZMod 3) : ℝ :=
  if t = 0 then -1 else if t = (if b then -1 else 1) then 1 else 0

def probe (u : ZMod L →+* ZMod 3) (i : Site L) (b : Bool) :=
  pattern u i.1 (!i.2) (fun t => polar i.2 * tone (xor i.2 b) t)

def anchor (u : ZMod L →+* ZMod 3) (i : Site L) :=
  pattern u i.1 i.2 (fun t => tone false t - tone true t)

omit [NeZero L] in
theorem probe_null (u : ZMod L →+* ZMod 3) (i : Site L) (b : Bool) :
    Null (probe u i b) := by
  apply pattern_null
  cases i with | mk p k => cases k <;> cases b <;> norm_num [triad,tone,polar,show (-1:ZMod 3) ≠ 1 by decide,
    show (1:ZMod 3) ≠ -1 by decide]

omit [NeZero L] in
theorem anchor_null (u : ZMod L →+* ZMod 3) (i : Site L) :
    Null (anchor u i) := by
  apply pattern_null
  norm_num [triad,tone,show (-1:ZMod 3) ≠ 1 by decide,show (1:ZMod 3) ≠ -1 by decide]

omit [NeZero L] in
theorem anchor_nonzero (u : ZMod L →+* ZMod 3) (i : Site L) : ∃ j, anchor u i j ≠ 0 := by
  refine ⟨(i.1 + offset L 0,i.2),?_⟩
  norm_num [anchor,pattern,paint_add,paint_offset,tone,show (1:ZMod 3) ≠ -1 by decide]

end Wick
end Kitaev
