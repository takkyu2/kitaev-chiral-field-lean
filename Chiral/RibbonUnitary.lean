module

public import Chiral.RibbonBasis

/-!
# Transporting all three rays and their relative phases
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
variable {u t : Ket d} {z : ℂ}

variable {U : Op d} {c : Triad d}

theorem act_ext (he : ∀ v, act X v = act Y v) : X = Y :=
  (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).injective (ContinuousLinearMap.ext he)

theorem act_inner (hu : U ∈ unitary (Op d)) (u v : Ket d) :
    inner ℂ (act U u) (act U v) = inner ℂ u v := by
  rw [act_adj,← act_mul,hu.1,act_one]

theorem act_iso (hu : U ∈ unitary (Op d)) (v : Ket d) :
    ‖act U v‖ = ‖v‖ := by
  have h := act_inner hu v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have he : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem act_dressed (hu : U ∈ unitary (Op d)) (X : Op d) (v : Ket d) :
    act (dress U X) (act U v) = act U (act X v) := by
  rw [dress,act_mul,← act_mul (star U),hu.1,act_one,act_mul]

theorem pure_dressed (U : Op d) (v : Ket d) : pure (act U v) = dress U (pure v) := by
  apply act_ext
  intro w
  rw [act_pure,act_adj,dress,act_mul,act_mul,act_pure,map_smul]

theorem Basis3.dressed (h : Basis3 P c) (hu : U ∈ unitary (Op d)) :
    Basis3 (dress U P) (fun i => act U (c i)) where
  normal i := (act_iso hu _).trans (h.normal _)
  orth i j e := (act_inner hu _ _).trans (h.orth i j e)
  total := by
    simp only [pure_dressed,dress,← h.total,Finset.mul_sum,Finset.sum_mul]

theorem compare_move (hv : ‖v‖ = 1) (hu : U ∈ unitary (Op d)) (Y : Op d)
    (h : ‖act X v-w‖ ≤ ε) :
    ‖act Y (act U v) - act U w‖ ≤ ε + ‖dress U X-Y‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (act (dress U X) (act U v)) _).trans
  rw [add_comm]
  refine add_le_add ?_ ?_
  · rw [act_dressed hu,← map_sub,act_iso hu]; exact h
  rw [norm_sub_rev,← act_sub]
  simpa only [act_iso hu,hv,mul_one] using act_le (dress U X-Y) (act U v)

end Ribbon
end Kitaev
