module

public import Chiral.ColumnsData

/-!
# Integer checks of the two residuals and of the three Gram entries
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

namespace Col

variable {T R P : Op d} {D : Ladder d} {n i j : ℕ} {x y z : Col}

def bounds (x : Col) (v u : ℤ) := valid 0 x && strict x &&
  decide (mass₁ x ≤ v * scale ∧ work x ≤ u * scale)

def halfMetric (x y : Col) : ℤ := twice (both x) (flow (both y))

def rawMetric (z : Col) :=
  4 * base^3 * square z + base^2 * twice z (flow z) + halfMetric z z

def rawOverlap (z : Col) :=
  4 * base^3 * scale * emptyKey z + halfMetric vac z

def rawD := 4 * base^3 * scale^2 + halfMetric vac vac
def denom := 4 * base^3 * scale^2
def total := base^2 * scale

def okW (w : Col) := decide (10^10 * square (diffW w) ≤ 325^2 * total^2)
def okZ (w z : Col) := decide (10^8 * square (diffZ w z) ≤ 275^2 * total^2)

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem basic_checks :
    bounds wTrial 4 24 = true ∧ bounds zTrial 28 168 = true ∧
    |emptyKey zTrial| ≤ 12*scale := by decide +kernel

theorem checkW : okW wTrial = true := by decide +kernel
theorem checkZ : okZ wTrial zTrial = true := by decide +kernel
theorem checkD : 100000 * rawD ≤ 257470 * denom := by decide +kernel
theorem checkO : 29565 * denom ≤ 1000 * rawOverlap zTrial := by decide +kernel
theorem checkB : rawMetric zTrial ≤ 446 * denom := by decide +kernel

end Col

end Bath

end Defect
end Kitaev
