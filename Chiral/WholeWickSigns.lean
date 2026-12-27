module

public import Chiral.MainStatement
public import Chiral.PairingWeights

/-!
# A sign on each letter in every Wick contraction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace BulkCAR
open Filter Topology Paths Effective
open scoped MatrixOrder

open QuasiFree

def factor (f : Label → ℂ) (l : List Label) := (l.map f).prod
def twistPair (f : Label → ℂ) (M : Label → Label → ℂ) (i j : Label) :=
  f i * f j * M i j

theorem twist_wick (f : Label → ℂ) (M : Label → Label → ℂ) (l : List Label) :
    wick (twistPair f M) l = factor f l * wick M l := by
  rw [show twistPair f M = tinted f M by funext i j; rw [twistPair,tinted]; ring]
  exact scale_wick f M l

end BulkCAR
end Kitaev
