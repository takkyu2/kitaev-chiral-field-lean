module

public import Chiral.GraphAdjoint

/-!
# Essential self-adjointness as an equality of partially defined operators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

def operator (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) : E →ₗ.[ℂ] E :=
  (graph j T).toLinearPMap

theorem operator_graph (hd : DenseRange j) (h : Symmetric j T) :
    (operator j T).graph = graph j T := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u,v⟩ hu (he : u = 0)
  subst u
  exact h.unique hd hu (graph j T).zero_mem

theorem operator_dense (hd : DenseRange j) (T : Module.End ℂ A) :
    Dense ((operator j T).domain : Set E) := by
  refine hd.mono ?_
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_map.mpr ⟨_,in_graph j T x,rfl⟩

theorem graph_adjoint [CompleteSpace E] (hd : DenseRange j) (h : Symmetric j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C) :
    (graph j T).adjoint = graph j T := by
  ext ⟨f,g⟩
  rw [Submodule.mem_adjoint_iff,adjoint_graph hd h hc hb f g]
  simp only [sub_eq_zero]
  constructor
  · intro hv a b hab
    have he := congrArg (conj : ℂ → ℂ) (hv a b hab)
    simpa only [inner_conj_symm] using he
  · intro hv a b hab
    have he := congrArg (conj : ℂ → ℂ) (hv a b hab)
    simpa only [inner_conj_symm] using he

theorem self_adjoint [CompleteSpace E] (hd : DenseRange j) (h : Symmetric j T)
    (hc : 0 ≤ C) (hb : SeriesBound j T C) : IsSelfAdjoint (operator j T) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (operator_dense hd T),operator_graph hd h,
    graph_adjoint hd h hc hb]

end AnalyticCore
end Kitaev
