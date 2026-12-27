module

public import Chiral.RibbonOperator
public import Chiral.RibbonFusion

/-!
# Column formulas for the two Ising generators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}

variable {c : Triad d}

theorem Basis3.psi_action (h : Basis3 P c) (a : Bool) :
    act (logical c (psi a)) (c 0) = c 0 ∧
    act (logical c (psi a)) (c (partner a)) = c (partner a) ∧
    act (logical c (psi a)) (c (partner (!a))) = -c (partner (!a)) := by
  refine ⟨?_,?_,?_⟩ <;> apply WithLp.ofLp_injective 2 <;> funext i <;>
    rw [h.coefficient] <;> cases a <;> simp [partner,psi,Fin.sum_univ_succ]

theorem Basis3.exchange_action (h : Basis3 P c) (a : Bool) :
    act (logical c (exchangePair a)) (c 0) = c (partner a) ∧
    act (logical c (exchangePair a)) (c (partner a)) = c 0 ∧
    act (logical c (exchangePair a)) (c (partner (!a))) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply WithLp.ofLp_injective 2 <;> funext i <;>
    rw [h.coefficient] <;> cases a <;> simp [partner,exchangePair,Fin.sum_univ_succ]

theorem three_cases {P : Fin 3 → Prop} (a : Bool) (h₀ : P 0) (h₁ : P (partner a))
    (h₂ : P (partner (!a))) : ∀ i, P i := by
  intro i
  cases a <;> fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂

omit [Fintype d] [DecidableEq d] in
theorem logical_sigma (c : Triad d) (a : Bool) :
    logical c (sigma a) = root • logical c (exchangePair a) := by
  rw [sigma,logical,Matrix.mul_smul,Matrix.smul_mul,logical]

end Ribbon
end Kitaev
