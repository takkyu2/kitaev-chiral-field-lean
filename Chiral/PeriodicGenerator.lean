module

public import Chiral.VectorEstimates
public import Chiral.AnalyticOperator

/-!
# The self-adjoint Hamiltonian on the periodic Hilbert space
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

open AnalyticCore

def generator (h : Common Q) : Hilbert h →ₗ.[ℂ] Hilbert h := operator (j h) (D h)

theorem graph_eq (h : Common Q) : (generator h).graph = graph (j h) (D h) :=
  operator_graph (dense_j h) j_symm

theorem selfAdjoint (h : Common Q) : IsSelfAdjoint (generator h) :=
  self_adjoint (dense_j h) j_symm (mul_nonneg (by norm_num) (speed_nn Q)) j_analytic

theorem generator_domain (h : Common Q) : Dense ((generator h).domain : Set (Hilbert h)) :=
  (selfAdjoint h).dense_domain

theorem action (h : Common Q) (X : Expr) :
    (psi h X, psi h (derivation Q X)) ∈ (generator h).graph := by
  have he := psi_eq (represent_D (Eventually.of_forall (values_local h X)))
  rw [graph_eq,← he]
  exact in_graph _ _ _

theorem ground (h : Common Q) : (vacuum h,0) ∈ (generator h).graph := by
  have hv := in_graph (j h) (D h) (localVec h .one)
  rw [vacuum_killed,map_zero] at hv
  rw [graph_eq]
  exact hv

theorem gap (h : Common Q) (hp : Excitation.Poincare Q)
    {u v : Hilbert h} (hu : (u,v) ∈ (generator h).graph) :
    Q.M/2 * (‖u‖^2 - ‖inner ℂ (vacuum h) u‖^2) ≤ (inner ℂ u v).re := by
  rw [graph_eq] at hu
  exact graph_bound (j_poincare hp) hu

theorem gap_orthogonal (h : Common Q) (hp : Excitation.Poincare Q)
    (u : (generator h).domain) (hu : inner ℂ (vacuum h) u.val = 0) :
    Q.M/2 * ‖u.val‖^2 ≤ (inner ℂ u.val (generator h u)).re := by
  simpa [hu] using gap h hp ((generator h).mem_graph u)

end GNS
end Kitaev
