module

public import Chiral.NoSoft

/-!
# The spectral calculus of the absolute energy on any flat torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {A : Op n}

omit [Fintype n] in
theorem double_diag (v : n → ℝ) :
    twice (rd v) = rd (Sum.elim v v) := by
  ext (_|_) (_|_) <;> simp [twice,rd,Matrix.diagonal_apply]

theorem flat_eval (c : Chart A) {U : Op n} (hu : U ∈ unitary (Op n)) {v : n → ℝ}
    (he : magnitude A = dress U (rd v)) (f : ℝ → ℝ) :
    c.eval (fun x => f |x|) = dress U (rd (fun i => f (v i))) :=
  Chart.invariant (A := magnitude A) ⟨c.U,c.ok,fun i => |c.v i|,c.magnitude_eq⟩
    ⟨U,hu,v,he⟩ f

variable {L : ℕ} [NeZero L] {k : Gauge L} {x y κ t u : ℝ} {m : ℕ}

theorem bands_eval (hl : Even L) (hg : nflux k = 0) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (c : Chart (matrix k x y κ)) (f : ℝ → ℝ) :
    c.eval (fun z => f |z|) = twice (dress (orbital k) (rd (fun i => f (bandHalf k x y κ i)))) := by
  have he : magnitude (matrix k x y κ) = twice (dress (orbital k) (rd (bandHalf k x y κ))) := by
    rw [matrix_bundle hl hg,(sheet_pair k hx hy hk).mag (orbital_unit _),bundle_real]
  rw [← twice_dress,double_diag] at he ⊢
  rw [flat_eval c (twice_unit (orbital_unit _)) he]
  congr 2
  funext i
  cases i <;> rfl

theorem orbital_entry (k : Gauge L) (r i : Cell L) : ‖orbital k r i‖ = (L:ℝ)⁻¹ := by
  simp [orbital,Grid.basis,Paths.gauge_unit k r]

theorem flat_diagonal (k : Gauge L) (v : Cell L → ℝ) (i : Pin L) :
    atD (twice (dress (orbital k) (rd v))) i = ((L:ℝ)^2)⁻¹ * ∑ j, v j := by
  have he (r : Cell L) : atD (dress (orbital k) (rd v)) r = ((L:ℝ)^2)⁻¹ * ∑ j, v j := by
    rw [atD_dressed,Finset.mul_sum]
    simp only [orbital_entry,inv_pow]
  cases i <;> exact he _

end Shell
end Kitaev
