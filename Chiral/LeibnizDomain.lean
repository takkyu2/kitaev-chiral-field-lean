module

public import Chiral.SpinRepresentation
public import Chiral.PeriodicGenerator

/-!
# The generator implements spin commutators throughout its domain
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

theorem leibniz_j (X : Expr) (x : LocalVec h) :
    j h (D h (left h X x)) =
      rep h (derivation Q X) (j h x) + rep h X (j h (D h x)) := by
  rw [rep_j,rep_j,← map_add]
  apply j_ext
  filter_upwards [large_commutator Q X] with w hw
  rw [values_D,left_eval,map_add,Pi.add_apply,left_eval,left_eval,hw,values_D]
  unfold bracket
  noncomm_ring

theorem commutator (X : Expr) {u v : Hilbert h} (hv : (u,v) ∈ (generator h).graph) :
    (rep h X u, rep h (derivation Q X) u + rep h X v) ∈ (generator h).graph := by
  rw [graph_eq] at hv ⊢
  let f (w : Hilbert h × Hilbert h) :=
    (rep h X w.1,rep h (derivation Q X) w.1 + rep h X w.2)
  have hf : Continuous f := by unfold f; fun_prop
  refine induction_graph hv (p := fun w => f w ∈ graph (j h) (D h))
    ((closed _ _).preimage hf) (fun x => ?_)
  change (rep h X (j h x),rep h (derivation Q X) (j h x) + rep h X (j h (D h x))) ∈ _
  rw [← leibniz_j,rep_j]
  exact in_graph _ _ _

end GNS
end Kitaev
