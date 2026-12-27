module

public import Chiral.RibbonMap
public import Chiral.RibbonTrace

/-!
# Transfer between two pure spin states inside a prescribed region
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}

variable {u v : Ket (Space L)}

/-- A contraction on a set of spins suffices. There is no dimension factor in
the squared norm estimate. -/
theorem local_transfer (I : Finset (Site L)) (he : 0 ≤ ε)
    (h : ∀ X ∈ exterior I,
      ‖mean (pure v) X - mean (pure u) X‖ ≤ ε * ‖X‖) :
    ∃ V : Obs L, V ∈ exterior Iᶜ ∧ ‖V‖ ≤ 1 ∧ ‖act V u - v‖^2 ≤ ε := by
  let Δ := pure v - pure u
  let D := Pauli.project (axes I) Δ
  have hd : D.IsHermitian := by
    change star (Pauli.project (axes I) Δ) = _
    rw [← (Pauli.project_spec _ _).2.2.2]
    have hh : star Δ = Δ := (pure_hermitian v).sub (pure_hermitian u)
    rw [hh]
  have ht (X : Obs L) : mean D X =
      mean (pure v) (Pauli.project (axes I).reverse X) -
      mean (pure u) (Pauli.project (axes I).reverse X) := by
    unfold D
    rw [project_trace]
    simp [Δ,mean,sub_mul]
  have hm : ∑ i, ‖positiveCols hd i‖^2 ≤ ε := by
    apply mass_le hd he
    intro X
    rw [ht]
    exact (h _ (erase_range X I)).trans
      (mul_le_mul_of_nonneg_left (Pauli.project_spec _ _).2.2.1 he)
  have hg : Dominates (exterior I) u v (positiveCols hd) := by
    intro X hX
    have hh := positiveCols_bound hd X
    rw [ht,erase_fixed (ext_mul (ext_star hX) hX),Complex.sub_re,act_sq,act_sq] at hh
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [family_norm]
    linarith only [hh]
  obtain ⟨V,hn,hv,hc⟩ := hg.transfer (ext_one I)
  refine ⟨V,?_,hn,hv.trans hm⟩
  intro i hi a
  apply hc _ (σ_hermitian _ _)
  intro X hX
  refine ext_mul ?_ hX
  intro j hj b
  exact σ_commute (fun (hij : i = j) => (Finset.mem_compl.mp hi) (hij.symm ▸ hj)) a b

end Ribbon
end Kitaev
