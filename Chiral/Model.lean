module

public import Chiral.MainStatement

/-!
# Flux observables and auxiliary twist energies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

/-- The outward component at each of the six vertices of the face based at r. -/
def hexagon {L : ℕ} [NeZero L] (r : Cell L) : Op (Space L) :=
  let x := r + (1,0)
  let y := r + (0,1)
  let z := r + ((1,0) + (0,1) : Cell L)
  (σ (r,false) 2 * (σ (x,true) 1 * σ (x,false) 0)) *
  (σ (z,true) 2 * (σ (y,false) 1 * σ (y,true) 0))

/-- Sum of all singular values, with multiplicities. -/
def sumSingular {d : Type} [Fintype d] [DecidableEq d] (A : Op d) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)
/-- Mean singular-value sum over two boundary phases. -/
def twistEnergy {d : Type} [Fintype d] [DecidableEq d] (X Y : Op d) (x y : ℝ) : ℝ :=
  Real.circleAverage (fun w => Real.circleAverage (fun z =>
    sumSingular (1 + w • y • Y + z • x • X)) 0 1) 0 1

/-- Signed shifts on the dimer lattice. True selects the negative sign. -/
def signedShift {L : ℕ} (e : Cell L) (u : Cell L → Bool) : Op (Cell L) :=
  Matrix.of fun r s => if s = r+e then (if u r then -1 else 1) else 0
def negativeFaces {L : ℕ} [NeZero L] (u w : Cell L → Bool) : ℕ :=
  ∑ r : Cell L, if (u r ^^ w (r+(1,0))) = (w r ^^ u (r+(0,1))) then 0 else 1

/-- The physical zero-flux projector. No gauge or fermion degrees of freedom. -/
def zeroFlux (L : ℕ) [NeZero L] : Op (Space L) :=
  ((Finset.univ : Finset (Cell L)).toList.map fun r =>
    (2 : ℂ)⁻¹ • (1 + hexagon r)).prod

end Kitaev
