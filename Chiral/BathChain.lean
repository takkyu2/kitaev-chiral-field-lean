module

public import Chiral.BathPoly

/-!
# Checks for Jacobi chains with a retained leakage row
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

open Coeff

structure Chain where
  first : ℤ
  diag : Vector
  hop : Vector
  polys : List Vector

namespace Chain

def p (c : Chain) (i : ℕ) := c.polys.getD i []

def α (c : Chain) (i : ℕ) := c.diag.getD i 0

def β (c : Chain) (i : ℕ) := c.hop.getD i 0

def γ (c : Chain) (i : ℕ) := if i = 0 then (0:ℤ) else c.β (i-1)

def basis (c : Chain) (i : ℕ) : ℝ → ℝ := row (c.p i)

def applyRow {E : Type} [Add E] [SMul ℝ E] (c : Chain) (v : ℕ → E) (i : ℕ) :=
  scalar (c.α i) • v i + scalar (c.β i) • v (i+1) + scalar (c.γ i) • v (i-1)

def remainder (c : Chain) (i : ℕ) :=
  plus (0 :: scale (6*base) (c.p i))
    (plus (scale (-c.α i) (c.p i))
      (plus (scale (-c.β i) (c.p (i+1))) (scale (-c.γ i) (c.p (i-1)))))

def tip (c : Chain) := plus [base^2] (scale (-c.first) (c.p 0))

def checkLine (c : Chain) (i : ℕ) := decide (|c.α i| ≤ 6*base ∧ |c.β i| ≤ 6*base ∧
                                           |c.γ i| ≤ 6*base ∧ weight₁ (c.remainder i) ≤ 10^45)

def checkChain (c : Chain) := decide (|c.first| ≤ base ∧ weight₁ c.tip ≤ 10^45) &&
    (List.range 14).all c.checkLine

def checkGram (c : Chain) (s : Profile) := (List.range 15).all fun i =>
    (List.range (i+1)).all fun j => pair s (c.p i) (c.p j) (if i = j then 1 else 0)

end Chain

end Bath

end Defect
end Kitaev
