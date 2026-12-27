module

public import Chiral.BathPort
public import Chiral.ValueBound

/-!
# Sparse integer columns on an ordered fermionic basis
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

/-- A signed integer column. At a split, the right subtree is multiplied
on the left by the creation operator of the indicated mode. -/
inductive Col where
  | v : ℤ → Col
  | br : ℕ → Col → Col → Col
  deriving Inhabited

namespace Col

def valid (n : ℕ) : Col → Bool
  | v _ => true
  | br i l r => decide (n ≤ i ∧ i < 30) && valid (i+1) l && valid (i+1) r

def strict : Col → Bool
  | v _ => true
  | br i l r => interior i && strict l && strict r

def mass₁ : Col → ℤ
  | v a => |a|
  | br _ l r => mass₁ l + mass₁ r

def work : Col → ℤ
  | v _ => 0
  | br _ l r => work l + work r + mass₁ r

def square : Col → ℤ
  | v a => a*a
  | br _ l r => square l + square r

def emptyKey : Col → ℤ
  | v a => a
  | br _ l _ => emptyKey l

def times (a : ℤ) : Col → Col
  | v b => v (a*b)
  | br i l r => br i (times a l) (times a r)

def addHead (a : ℤ) : Col → Col
  | v b => v (a+b)
  | br i l r => br i (addHead a l) r

def insertAt (i : ℕ) (r : Col) (u w : Col → Col) : Col → Col
  | v b => br i (u (v b)) r
  | br j s t =>
    if i < j then br i (u (br j s t)) r
    else if i = j then br i (u s) (w t)
    else br j (insertAt i r u w s) t

def plus : Col → Col → Col
  | v a => addHead a
  | br i l r => insertAt i r (plus l) (plus r)

def push (i : ℕ) : Col → Col
  | v a => br i (v 0) (v a)
  | br j l r =>
    if i < j then br i (v 0) (br j l r)
    else if i = j then br i (v 0) l
    else br j (push i l) (times (-1) (push i r))

def pull (i : ℕ) : Col → Col
  | v _ => v 0
  | br j l r =>
    if i < j then v 0
    else if i = j then r
    else br j (pull i l) (times (-1) (pull i r))

def shift (ch : Bool → Chain) (i : ℕ) (r : Col) :=
  plus (times (stepA ch i) (push i r))
    (plus (times (stepB ch i) (push (i+1) r)) (times (stepC ch i) (push (i-1) r)))

def motion (ch : Bool → Chain) : Col → Col
  | v _ => v 0
  | br i l r => plus (motion ch l) (plus (shift ch i r) (push i (motion ch r)))

abbrev flow := motion chain

def lower (x : Col) :=
  plus (times plusChain.first (pull 0 x)) (times minusChain.first (push 15 x))

def upper (x : Col) :=
  plus (times plusChain.first (push 0 x)) (times minusChain.first (pull 15 x))

def both (x : Col) := plus (lower x) (upper x)

/-- Multiplied by the square of the common Jacobi denominator. -/
def payment (x : Col) := plus (times base (flow x))
  (plus (times (2*base^2) x) (times (-4) (upper (lower x))))

def scale : ℤ := 10^10
def vac := v scale

def diffW (w : Col) := plus (times base (upper vac)) (times (-1) (payment w))

def diffZ (w z : Col) :=
  plus (times (base^2) vac) (plus (times (4*base) (both w)) (times (-1) (payment z)))

def twice (x y : Col) := square (plus x y) - square x - square y

end Col

end Bath

end Defect
end Kitaev
