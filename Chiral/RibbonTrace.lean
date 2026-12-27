module

public import Chiral.CutoffMap
public import Chiral.RibbonPositive

/-!
# Trace duality for erasing a prescribed set of spins
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Pauli
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}

def exterior (I : Finset (Site L)) : Submodule ℂ (Obs L) where
  carrier := {X | ∀ i ∈ I, ∀ a, Commute X (σ i a)}
  zero_mem' _ _ _ := Commute.zero_left _
  add_mem' h g i hi a := (h i hi a).add_left (g i hi a)
  smul_mem' z _ h i hi a := (h i hi a).smul_left z

theorem ext_one (I : Finset (Site L)) : (1 : Obs L) ∈ exterior I :=
  fun _ _ _ => Commute.one_left _

theorem ext_mul (hx : X ∈ exterior I) (hy : Y ∈ exterior I) : X * Y ∈ exterior I :=
  fun i hi a => (hx i hi a).mul_left (hy i hi a)

theorem ext_star (hx : X ∈ exterior I) : star X ∈ exterior I := by
  intro i hi a
  have h := congrArg star (hx i hi a).eq
  rw [star_mul,star_mul,show star (σ i a) = σ i a from σ_hermitian _ _] at h
  exact h.symm

theorem av_trace (i : Index (Site L)) (A X : Obs L) :
    mean (av i A) X = mean A (av i X) := by
  have h : trace (gen i * A * gen i * X) = trace (A * (gen i * X * gen i)) := by
    rw [mul_assoc,mul_assoc,trace_mul_comm (gen i)]
    simp only [mul_assoc]
  simp only [mean,av_apply,average,Pauli.swap,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,
    trace_smul,trace_add,h]

theorem project_add (l : List (Index (Site L))) (i : Index (Site L)) (A : Obs L) :
    project (l++[i]) A = project l (av i A) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (av j) ih

theorem project_trace (l : List (Index (Site L))) (A X : Obs L) :
    mean (project l A) X = mean A (project l.reverse X) := by
  induction l generalizing X with
  | nil => rfl
  | cons j l ih =>
    change mean (av j (project l A)) X = _
    rw [av_trace,ih,List.reverse_cons,project_add]

def axes (I : Finset (Site L)) := (I ×ˢ (Finset.univ : Finset Bool)).toList

theorem erase_range (X : Obs L) (I : Finset (Site L)) :
    project (axes I).reverse X ∈ exterior I := by
  intro i hi
  apply Propagation.all_axes
  exact fun b => (project_spec _ X).1 (i,b) (Or.inl (by simp [axes,hi]))

theorem erase_fixed (h : X ∈ exterior I) : project (axes I).reverse X = X := by
  apply (project_spec _ X).2.1
  rintro ⟨i,b⟩ hi
  simp [axes] at hi
  exact h i hi _

end Ribbon
end Kitaev
