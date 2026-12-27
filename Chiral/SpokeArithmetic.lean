module

public import Chiral.SpokeDot
public import Chiral.SpokeJacobi
public import Chiral.SpokeRotate

/-!
# Integer actions of the two-source system in the aligned basis
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Defect.Bath Defect.Bath.Col
open scoped MatrixOrder

/-- Numbers in a coefficient column are stored with the factor Col.scale.
    Each of the five output columns has the further common factor multiple. -/
def multiple : ℤ := 12*base

def flip (x : Col) := plus (push 0 x) (pull 0 x)
def swing (i : ℕ) (x : Col) := plus (push i x) (times (-1) (pull i x))

def longitudinal (x : Col) :=
  plus (times (commonChain.α 0) (swing 0 x)) (times (commonChain.β 0) (swing 1 x))

def neighbor (x : Col) :=
  plus (longitudinal x) (times (6*verticalChain.first) (swing 15 x))

def toll (x : Col) :=
  plus (times 12 (motion radialChain x)) (times 4 (flip (neighbor x)))

def weightCol (x : Col) :=
  plus (times multiple x)
    (plus (times 12 (motion radialChain x)) (times 6 (flip (longitudinal x))))

def deltaW (w : Col) :=
  plus (plus (times (6*base) (flip vac)) (neighbor vac)) (times (-1) (toll w))

def deltaZ (w z : Col) :=
  plus (plus (times multiple vac) (times (4*multiple) (flip w))) (times (-1) (toll z))

def deltaJ (z j : Col) :=
  plus (plus (times 2 (weightCol (rotate 1 z))) (times (-multiple) vac)) (times (-1) (toll j))

def deltaK (j k : Col) :=
  plus (times (4*multiple) (flip j)) (times (-1) (toll k))

def powerCheck (x : Col) (n d : ℤ) :=
  decide (d^2 * square x ≤ (n*multiple*scale)^2)

def valueCheck (x y : Col) (lo : ℤ) :=
  let r := 2 * 10^6 * dot x y
  let d := multiple*scale^2
  decide (lo*d ≤ r ∧ r ≤ (lo+1)*d)

def headCheck (z : Col) := decide (
  -23987625*scale ≤ -2 * 10^6 * emptyKey z ∧ -2 * 10^6 * emptyKey z ≤ -23987624*scale)

end Defect.Spokes
end Kitaev
