module

public import Chiral.BoundaryFamily

/-!
# Both sides have positive bare bias and comparable perturbation size
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Claim.Boundary
open Filter Topology WeakSpin
open scoped MatrixOrder

variable {Q : Input} {X : Triple} {g : Triple → ℝ}
variable {ρ c r τ η A D e b d u t z : ℝ}

variable {ε : ℝ → ℝ} {s j : ℝ}

theorem branch_bias (hg : 1 ≤ g X) (hg' : |g X| ≤ 630)
    (ht : 0 < t) (hu : threshold ε (16*t) ≤ t^3) (hs : |s| = 1) (j : ℝ) :
    0 < (branch g ε X t j s).κ ∧ (branch g ε X t j s).κ ≤ (16*t)^3 := by
  have hx := threshold_pos ε (by positivity : (0:ℝ) < 16*t)
  have hy : |s*threshold ε (16*t)| ≤ t^3 := by
    rw [abs_mul,hs,one_mul,abs_of_pos hx]
    exact hu
  have hhi := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hg') (pow_pos ht 3).le
  have hlo := mul_le_mul_of_nonneg_right hg (pow_pos ht 3).le
  simp only [branch,exampleInput]
  constructor <;> linarith only [hlo,hhi,pow_pos ht 3,abs_le.mp hy]

theorem example_q (hx : energyUnit X = 1) (hj : |j| = 1)
    (ht : 0 < t) (hb : 0 ≤ b) (hb' : b ≤ (16*t)^3) :
    13*t ≤ (exampleInput X t j b).q ∧ (exampleInput X t j b).q ≤ 16*t := by
  rw [Input.q,example_exchange X b ht hj,example_norm X j b ht,
    show (exampleInput X t j b).energy = 1 from hx,div_one,div_one]
  refine ⟨le_max_of_le_left (by linarith),max_le (by linarith) ?_⟩
  change |b|^((1:ℝ)/3) ≤ _
  rw [abs_of_nonneg hb]
  apply (Real.rpow_le_rpow hb hb' (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 16*t)]
  norm_num

theorem branch_q (hg : 1 ≤ g X) (hg' : |g X| ≤ 630) (hx : energyUnit X = 1)
    (ht : 0 < t) (hu : threshold ε (16*t) ≤ t^3) (hj : |j| = 1) (hs : |s| = 1) :
    0 < (branch g ε X t j s).κ ∧ 13*t ≤ (branch g ε X t j s).q ∧
      (branch g ε X t j s).q ≤ 16*t := by
  obtain ⟨h,h'⟩ := branch_bias hg hg' ht hu hs j
  exact ⟨h,example_q hx hj ht h.le h'⟩

theorem branch_abs (hx : energyUnit X = 1) (ht : 0 < t) (hs : |s| = 1) :
    |signedMass g (branch g ε X t j s)| = threshold ε (16*t) := by
  rw [branch_mass hx,abs_mul,hs,one_mul,abs_of_pos (threshold_pos _ (by positivity))]

theorem branch_leading (hx : energyUnit X = 1) (ht : 0 < t) (hs : |s| = 1) :
    mixedMass g (branch g ε X t j s) = 4 * nodeFactor X * threshold ε (16*t) := by
  rw [mixedMass,branch_abs hx ht hs,show (branch g ε X t j s).energy = 1 from hx,
    branch,example_axes hx]
  ring

end Claim.Boundary
end Kitaev
