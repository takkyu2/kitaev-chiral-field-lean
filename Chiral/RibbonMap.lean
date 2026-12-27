module

public import Chiral.RibbonFit

/-!
# A contractive intertwiner from domination of exterior expectations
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

variable {S : Submodule ℂ (Op d)} {c : d → Ket d}

def Dominates (S : Submodule ℂ (Op d)) (a b : Ket d) (c : d → Ket d) : Prop :=
  ∀ X ∈ S, ‖act X b‖ ≤ ‖family a c X‖

theorem Dominates.unique (h : Dominates S a b c)
    (hx : Fits S a c v X) (hy : Fits S a c v Y) : act X b = act Y b := by
  have he := h _ (S.sub_mem hx.1 hy.1)
  rw [family_sub,← hx.2,← hy.2,sub_self,norm_zero,act,map_sub,
    _root_.sub_apply,norm_le_zero_iff,sub_eq_zero] at he
  exact he

theorem represent_map (U : Ket d →ₗ[ℂ] Ket d) :
    ∃ A : Op d, ∀ v, act A v = U v := by
  obtain ⟨A,hA⟩ := (Matrix.toEuclideanLin (n := d) (m := d) (𝕜 := ℂ)).surjective U
  refine ⟨A,fun v => ?_⟩
  exact LinearMap.congr_fun hA v

theorem act_add (X Y : Op d) (v : Ket d) : act (X+Y) v = act X v + act Y v := by
  rw [act,map_add]; rfl

theorem act_smul (z : ℂ) (X : Op d) (v : Ket d) : act (z • X) v = z • act X v := by
  rw [act,map_smul]; rfl

def makeLinear {V : Type} [AddCommGroup V] [Module ℂ V] (f : V → V)
    (ha : ∀ v w, f (v+w) = f v + f w) (hs : ∀ (z : ℂ) v, f (z • v) = z • f v) :
    V →ₗ[ℂ] V where
  toFun := f
  map_add' := ha
  map_smul' := hs

theorem makeLinear_apply {V : Type} [AddCommGroup V] [Module ℂ V] (f : V → V) (ha hs)
    (v : V) : makeLinear f ha hs v = f v := rfl

theorem Dominates.linear_from (h : Dominates S a b c) (f : Ket d → Op d)
    (hf : ∀ v, Fits S a c v (f v)) :
    ∃ U : Ket d →ₗ[ℂ] Ket d, ∀ v X, Fits S a c v X → U v = act X b := by
  let g := fun v => act (f v) b
  have hadd (v w : Ket d) : g (v+w) = g v + g w := by
    unfold g
    rw [h.unique (hf (v+w)) ((hf v).add (hf w)),act_add]
  have hsmul (z : ℂ) (v : Ket d) : g (z • v) = z • g v := by
    unfold g
    rw [h.unique (hf (z • v)) ((hf v).scale z),act_smul]
  refine ⟨makeLinear g hadd hsmul,?_⟩
  intro v X hx
  rw [makeLinear_apply]
  exact h.unique (hf v) hx

theorem Dominates.linear (h : Dominates S a b c) :
    ∃ U : Ket d →ₗ[ℂ] Ket d, ∀ v X, Fits S a c v X → U v = act X b := by
  choose f hf using fit_exists S a c
  exact h.linear_from f hf

theorem Dominates.exists_matrix (h : Dominates S a b c) :
    ∃ A : Op d, ∀ v X, Fits S a c v X → act A v = act X b := by
  obtain ⟨U,hU⟩ := h.linear
  obtain ⟨A,hA⟩ := represent_map U
  exact ⟨A,fun v X hx => (hA v).trans (hU v X hx)⟩

theorem Dominates.transfer (h : Dominates S a b c) (ho : 1 ∈ S) :
    ∃ A : Op d, ‖A‖ ≤ 1 ∧ ‖act A a - b‖^2 ≤ ∑ i, ‖c i‖^2 ∧
      ∀ B : Op d, B.IsHermitian → (∀ X ∈ S, B * X ∈ S) → Commute A B := by
  obtain ⟨A,hA⟩ := h.exists_matrix
  refine ⟨A,?_,?_,?_⟩
  · rw [← act_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    obtain ⟨X,hX⟩ := fit_exists S a c v
    rw [hA _ _ hX,one_mul]
    exact (h _ hX.1).trans hX.bound
  · obtain ⟨X,hX⟩ := fit_exists S a c a
    have he : act (X-1) b = act X b - b := by simp [act]
    rw [hA _ _ hX,← he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h _ (S.sub_mem hX.1 ho)) 2).trans (hX.error ho)
  intro B hb hs
  apply (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨X,hX⟩ := fit_exists S a c v
  change act (A * B) v = act (B * A) v
  rw [act_mul,act_mul,hA _ _ hX,hA _ _ (hX.multiply hb hs),act_mul]

end Ribbon
end Kitaev
