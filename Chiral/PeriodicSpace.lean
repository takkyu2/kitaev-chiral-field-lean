module

public import Chiral.GapInverse
public import Chiral.RepresentationLaws
public import Chiral.LeibnizDomain

/-!
# The periodic spin GNS representation and the isolated vacuum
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

open SpectralGap

theorem spectralData (h : Common Q) (hp : Excitation.Poincare Q) :
    Data (generator h).graph (vacuum h) (Q.M/2) := by
  refine ⟨?_,?_,vacuum_unit h,ground h,fun _ _ hv => gap h hp hv⟩
  · rw [graph_eq]; exact AnalyticCore.closed _ _
  · rw [graph_eq]
    exact AnalyticCore.adjoint_graph (dense_j h) j_symm
      (mul_nonneg (by norm_num) (speed_nn Q)) j_analytic

def Periodic (Q : Input) : Prop := Claim.Plane Q Q.M

theorem periodic_of (h : Common Q) {e : ℝ} (hs : SpinPhase Q e) : Periodic Q := by
  have hp := Excitation.poincare hs
  have hd := spectralData h hp
  exact ⟨Hilbert h,inferInstance,inferInstance,inferInstance,rep h,vacuum h,generator h,
    ⟨vacuum_unit h,cyclic h,fun X => by rw [expectation]; exact h.state_limit X,
    fun _ _ => rep_eq h,rep_one h,rep_mul h,rep_add h,rep_smul h,rep_adj h⟩,selfAdjoint h,
    ground h,fun X _ _ => GNS.commutator X,hd.bound,fun _ => hd.unique (half_pos hs.1),
    fun _ => hd.resolve⟩

end GNS
end Kitaev
