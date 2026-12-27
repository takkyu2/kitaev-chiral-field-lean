module

public import Chiral.Model

/-!
# Closed graphs of densely defined symmetric relations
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

def Symmetric (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) :=
  ∀ x y, inner ℂ (j (T x)) (j y) = inner ℂ (j x) (j (T y))

def core (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) := j.prod (j.comp T)

def graph (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) :=
  (core j T).range.topologicalClosure

theorem closed (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) :
    IsClosed (graph j T : Set (E × E)) := Submodule.isClosed_topologicalClosure _

theorem in_graph (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) (x : A) :
    (j x,j (T x)) ∈ graph j T :=
  subset_closure (s := Set.range (core j T)) ⟨x,rfl⟩

theorem induction_graph {v : E × E} (hv : v ∈ graph j T) {p : E × E → Prop}
    (hp : IsClosed {v | p v}) (hh : ∀ x, p (j x,j (T x))) : p v :=
  closure_minimal (s := Set.range (core j T)) (by rintro _ ⟨x,rfl⟩; exact hh x) hp hv

theorem Symmetric.extended (h : Symmetric j T) {u v : E × E}
    (hu : u ∈ graph j T) (hv : v ∈ graph j T) :
    inner ℂ u.2 v.1 = inner ℂ u.1 v.2 := by
  refine induction_graph hu (p := fun w => inner ℂ w.2 v.1 = inner ℂ w.1 v.2)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x => ?_)
  exact induction_graph hv (p := fun w => inner ℂ (j (T x)) w.1 = inner ℂ (j x) w.2)
    (isClosed_eq (by fun_prop) (by fun_prop)) (h x)

theorem Symmetric.unique (h : Symmetric j T) (hd : DenseRange j)
    {u v v' : E} (hu : (u,v) ∈ graph j T) (hv : (u,v') ∈ graph j T) : v = v' := by
  have hm : ∀ b, inner ℂ v b = inner ℂ v' b := fun b =>
    hd.induction_on (p := fun w => inner ℂ v w = inner ℂ v' w) b
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x =>
        (h.extended hu (in_graph j T x)).trans (h.extended hv (in_graph j T x)).symm)
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_left,hm,sub_self]

theorem graph_bound {Ω : E}
    (h : ∀ x, a * (‖j x‖^2 - ‖inner ℂ Ω (j x)‖^2) ≤ (inner ℂ (j x) (j (T x))).re)
    (hw : (f,g) ∈ graph j T) :
    a * (‖f‖^2 - ‖inner ℂ Ω f‖^2) ≤ (inner ℂ f g).re :=
  induction_graph hw (p := fun v =>
    a * (‖v.1‖^2 - ‖inner ℂ Ω v.1‖^2) ≤ (inner ℂ v.1 v.2).re)
    (isClosed_le (by fun_prop) (by fun_prop)) h

end AnalyticCore
end Kitaev
