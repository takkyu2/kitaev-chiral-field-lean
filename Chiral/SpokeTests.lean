module

public import Chiral.SpokeClose

/-!
# Transfer of four tested columns to physical spin equations
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Wick Bath Bath.Col
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {E G : Axis → Op d} {a : Axis} {z w F j k V W : Op d}
variable {u v r : ℝ}

/-- One integer certificate read in the vacuum seminorm. -/
structure Tests (R z F V W J K j k : Op d) : Prop where
  value : testValue R z F V W j k ∈ Set.Icc (611969/1000) (611970/1000)
  rw : gram R 1 W W ≤ (1613/10^6)^2
  rz : gram R 1 V V ≤ (102/10^4)^2
  rj : gram R 1 J J ≤ (154/1000)^2
  rk : gram R 1 K K ≤ (19/10)^2

/-- Norm errors are on representatives acting on the right support. -/
theorem fit_of_tests {F' K : Op d}
    (hr : State R) (hw : P*w = w) (hz : P*z = z)
    (hw' : Close R (residualW P T A E a w) W (2/10^7))
    (hv' : Close R (residualZ P T A E a w z) V (1/10^6))
    (hf' : Close R F F' (2/10^6))
    (hj' : Close R (firstDefect F (price T E a) j) J (2/10^5))
    (hk' : Close R (nextDefect A (price T E a) j k) K (1/10^4))
    (ht : ‖z‖ ≤ 30) (hj : ‖j‖ ≤ 430) (hk : ‖k‖ ≤ 2100)
    (hh : Tests R z F' V W J K j k) : Fit R P T A E a w z F j k where
  primal := ⟨hw,hz,near_self hr hw' (by norm_num) hh.rw (by norm_num),
    near_self hr hv' (by norm_num) hh.rz (by norm_num)⟩
  dualZ := near_self hr hj' (by norm_num) hh.rj (by norm_num)
  dualW := near_self hr hk' (by norm_num) hh.rk (by norm_num)
  value := near_value hr hf' hv' hw' ht hj hk hh.value

end Defect.Spokes
end Kitaev
