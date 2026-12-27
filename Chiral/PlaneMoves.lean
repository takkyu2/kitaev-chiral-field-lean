module

public import Chiral.Microscopic

/-!
# The dual obstruction to reducing a finite spin word to bonds
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter
open scoped MatrixOrder

abbrev Link := Tile × Axis
abbrev Bits := Letter →₀ Bit

def origin (i : Strip) (a : Axis) := if i.2 then i.1 - shift a else i.1
def edge (r : Tile) (a : Axis) : List Letter :=
  [((r,false),a), ((r+shift a,true),a)]
def onsite (i : Strip) : List Letter := [(i,0),(i,1),(i,2)]
def bit (x : Letter) : Bits := Finsupp.single x 1
def code (l : List Letter) : Bits := (l.map bit).sum

def moves : Submodule Bit Bits :=
  Submodule.span Bit {v | (∃ i, v = code (onsite i)) ∨ (∃ r a, v = code (edge r a))}

def corners (p : Tile) (a : Axis) : Tile × Tile :=
  ![(p,p-(0,1)),(p,p-(1,0)),(p-(1,0),p-(0,1))] a

def faces (x : Letter) := corners (origin x.1 x.2) x.2
def pick (f : Tile → Bit) (x : Letter) := f (faces x).1 + f (faces x).2

theorem cancel (x : Bit) : x+x = 0 := by revert x; decide

theorem step_fn (f : ℤ → Bit) (c : Bit) :
    ∃ m : ℤ → Bit, m 0 = c ∧ ∀ n, m n + m (n-1) = f n := by
  let a : ℕ → Bit := Nat.rec c (fun n v => f (n+1)+v)
  let b : ℕ → Bit := Nat.rec c (fun n v => f (-(n:ℤ))+v)
  let m : ℤ → Bit
    | .ofNat n => a n
    | .negSucc n => b (n+1)
  refine ⟨m,rfl,?_⟩
  rintro (_|n)
  · rename_i k
    cases k with
    | zero =>
      change c+(f 0+c) = f 0
      rw [add_left_comm,cancel,add_zero]
    | succ k =>
      rw [show Int.ofNat (k+1)-1 = Int.ofNat k by change ((k:ℤ)+1)-1 = k; ring]
      change f ((k:ℤ)+1)+a k+a k = f ((k:ℤ)+1)
      rw [add_assoc,cancel,add_zero]
  change b (n+1)+(f (-((n:ℤ)+1))+b (n+1)) = f (-((n:ℤ)+1))
  rw [add_left_comm,cancel,add_zero]

theorem by_steps (f : ℤ → Bit) (h : ∀ n, f n + f (n-1) = 0) (h₀ : f 0 = 0) :
    ∀ n, f n = 0 := by
  have he (n : ℤ) : f n = f (n-1) := add_right_cancel ((h n).trans (cancel _).symm)
  intro n
  induction n using Int.induction_on with
  | zero => exact h₀
  | succ n ih => rwa [he,add_sub_cancel_right]
  | pred n ih => rwa [← he]

end PlaneSpin
end Kitaev
