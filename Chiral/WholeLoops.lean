module

public import Chiral.MainStatement
public import Chiral.OffDiag

/-!
# Axial circuits remove artificial long routes on a torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {p : Cell L} {a : Bool} {i j : Label}
variable {P R U : Obs L} {x y m : ℝ} {V : Symbol}

theorem turn_succ (q : Cell L) (a : Bool) (n : ℕ) :
    around q a (n+1) = around q a n * link (q+lineCell L a n) a := by
  rw [around,List.range_succ,word_append,word_cons,word_nil,mul_one]
  rfl

theorem turn_path (q : Cell L) (a : Bool) (n : ℕ) :
    Paths.Path q (q+lineCell L a n) (around q a n) := by
  induction n with
  | zero =>
    have h : lineCell L a 0 = 0 := by cases a <;> simp [lineCell]
    rw [h,add_zero]
    exact Paths.Path.refl _
  | succ n ih =>
    rw [turn_succ,line_succ,← add_assoc]
    exact ih.join (Paths.Path.single _ _)

theorem full_path (q : Cell L) (a : Bool) : Paths.Path q q (around q a L) := by
  have h : lineCell L a L = 0 := by cases a <;> simp [lineCell]
  simpa only [h,add_zero] using turn_path q a L

theorem lap_path (q : Cell L) (a : Bool) (z : ℤ) : Paths.Path q q (lap q a z) := by
  unfold lap
  split
  · exact full_path _ _
  exact Paths.Path.refl _

theorem loops_reflect (L : ℕ) [NeZero L] (i : Label) : Reflection (loops L i) :=
  (lap_path _ _ _).loop.mul (lap_path _ _ _).loop
    ((lap_path _ _ _).comm (lap_path _ _ _))

theorem lap_string (q : Cell L) (a : Bool) (z : ℤ) (j : Pin L) :
    Commute (lap q a z) (stringLeg j) := by
  have h := lap_path q a z
  have hw (r : Cell L) : Commute (lap q a z) (wire r) :=
    (h.comm (turn_path _ _ _)).mul_right (h.comm (turn_path _ _ _))
  cases j with
  | inl r => exact hw _
  | inr r =>
    have hd : Commute (lap q a z) (az r) := by simpa using h.dimer r
    exact ((hw r).mul_right hd).smul_right _

theorem loops_string (L : ℕ) [NeZero L] (i : Label) (j : Pin L) :
    Commute (loops L i) (stringLeg j) :=
  (lap_string _ _ _ j).mul_left (lap_string _ _ _ j)

theorem loops_comm (L : ℕ) [NeZero L] (i j : Label) :
    Commute (loops L i) (loops L j) := by
  have h (q : Cell L) (b : Bool) (z : ℤ) : Commute (lap q b z) (loops L j) :=
    ((lap_path q b z).comm (lap_path _ _ _)).mul_right
      ((lap_path q b z).comm (lap_path _ _ _))
  exact (h _ _ _).mul_left (h _ _ _)

theorem turn_add (q : Cell L) (a : Bool) (n k : ℕ) :
    around q a (n+k) = around q a n * around (q+lineCell L a n) a k := by
  induction k with
  | zero => simp [around]
  | succ k ih =>
    have he : lineCell L a (n+k) = lineCell L a n + lineCell L a k := by
      cases a <;> simp [lineCell]
    rw [← Nat.add_assoc,turn_succ,ih,turn_succ,he,← add_assoc,mul_assoc]

end BulkCAR
end Kitaev
