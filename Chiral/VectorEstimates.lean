module

public import Chiral.VectorCompletion
public import Chiral.VectorSymmetry
public import Chiral.CommIterates

/-!
# A common radius of analyticity and the energy gap on test vectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace GNS
open Filter Frequency Paths WeakSpin SpinLimit
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {Q : Input} {h : Common Q} {X Y Z : Expr} {z : ℂ}
variable {x y w : LocalVec h}

theorem j_symm (x y : LocalVec h) :
    inner ℂ (j h (D h x)) (j h y) = inner ℂ (j h x) (j h (D h y)) := by
  rw [inner_j,inner_j,symmetric]

theorem j_poincare (hp : Excitation.Poincare Q) (x : LocalVec h) :
    Q.M/2 * (‖j h x‖^2 - ‖inner ℂ (vacuum h) (j h x)‖^2) ≤
      (inner ℂ (j h x) (j h (D h x))).re := by
  obtain ⟨X,hX⟩ := represent x
  have he : ‖psi h X‖^2 = (periodic Q (X.adj.mul X)).re := by
    rw [← inner_psi h,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [psi_eq hX,psi_eq (represent_D hX),he,vacuum_inner,inner_psi]
  exact periodic_gap h hp X

theorem powers (n : ℕ) (x : LocalVec h) (w : Reading Q) :
    values h ((D h ^ n) x) w = (ad (Q.H w.t.side) ^ n) (values h x w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (values_D _ _).trans (congrArg (bracket (Q.H w.t.side)) ih)

theorem j_analytic (x : LocalVec h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖j h ((D h ^ n) x)‖ ≤
      (2*speed Q)^n * n.factorial * A := by
  obtain ⟨X,hX⟩ := represent x
  let m := (X.span+1)^2
  refine ⟨2^m*|X.weight|,by positivity,fun n => j_bound ?_⟩
  filter_upwards [hX] with w hw
  rw [powers,hw]
  have hu : (Propagation.cells w.t.center X.span).card ≤ 16*m :=
    (Propagation.cells_card _ _).trans (Nat.mul_le_mul_right _ (by decide))
  have hs := speed_nn Q
  apply (factorial_bound Q (on_ball (X.supported w.t)) hu n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left ((X.budget w.t).trans (le_abs_self _)) (by positivity)

end GNS
end Kitaev
