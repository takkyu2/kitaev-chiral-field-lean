module

public import Chiral.FilterEstimate

/-!
# The commutant of the one-site X and Z operators on spin space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Pauli
open Frequency
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C : Op (Spin ι)}

abbrev Index (ι : Type) := ι × Bool

def gen (i : Index ι) := σ i.1 (if i.2 then 2 else 0)

def dual (i : Index ι) : Index ι := (i.1,!i.2)

theorem reflect (i : Index ι) : Reflection (gen i) := σ_reflection _ _

@[simp] theorem gen_norm (i : Index ι) : ‖gen i‖ = 1 := norm_σ _ _

theorem symp (i j : Index ι) : Cross (gen i) (gen j) (δ (dual i) j) := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h : i = j
  · subst j
    cases a <;> cases b <;> simp [gen,dual,δ,Commute.refl,σ_anticommute _ (by decide : (0:Axis) ≠ 2)]
  simpa [gen,dual,δ,h] using σ_commute h (if a then 2 else 0) (if b then 2 else 0)

theorem gen_diag (h : ∀ j, Commute A (gen j)) {s t : Spin ι} (hn : s ≠ t) : A s t = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := Function.ne_iff.mp hn
  have he : σ i 2 * A = A * σ i 2 := (h (i,true)).symm.eq
  have hv := congrArg (fun X : Op (Spin ι) => X s t) he
  have hl : (σ i 2 * A) s t = star ((Aᴴ * σ i 2) t s) := by
    rw [← conjTranspose_apply,conjTranspose_mul,(σ_hermitian _ _).eq,conjTranspose_conjTranspose]
  rw [hl,mul_σ_apply,mul_σ_apply,conjTranspose_apply] at hv
  simp only [turn,ite_true] at hv
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht,phase] at hi hv <;>
    exact neg_eq_self.mp (by first | exact hv | exact hv.symm)

theorem flip_diag (h : ∀ j, Commute A (gen j)) (i : ι) (s : Spin ι) :
    A (turn i 0 s) (turn i 0 s) = A s s := by
  have he : A * σ i 0 = σ i 0 * A := (h (i,false)).eq
  have hv := congrArg (fun X : Op (Spin ι) => X (turn i 0 s) s) he
  have hl : (σ i 0 * A) (turn i 0 s) s = star ((Aᴴ * σ i 0) s (turn i 0 s)) := by
    rw [← conjTranspose_apply,conjTranspose_mul,(σ_hermitian _ _).eq,conjTranspose_conjTranspose]
  rw [hl,mul_σ_apply,mul_σ_apply,turn_turn,conjTranspose_apply] at hv
  simpa [phase] using hv

theorem diag_mod (h : ∀ j, Commute A (gen j)) (S : Finset ι) (s t : Spin ι)
    (he : ∀ i, i ∉ S → s i = t i) : A s s = A t t := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have hu : s = t := funext fun i => he i (by simp)
    rw [hu]
  | @insert i S hi ih =>
    by_cases hu : s i = t i
    · exact ih s (fun j hj => by
        by_cases ha : j = i
        · rwa [ha]
        exact he j (by simp [ha,hj]))
    rw [← flip_diag h i s]
    refine ih _ (fun j hj => ?_)
    by_cases ha : j = i
    · subst j
      cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hu ⊢
    rw [turn_other ha]
    exact he j (by simp [ha,hj])

theorem commutant (h : ∀ j, Commute A (gen j)) : ∃ c : ℂ, A = c • (1:Op (Spin ι)) := by
  let z : Spin ι := fun _ => false
  refine ⟨A z z,?_⟩
  ext s t
  rw [Matrix.smul_apply,Matrix.one_apply]
  split
  next he => subst t; rw [smul_eq_mul,mul_one]; exact diag_mod h Finset.univ _ _ (by simp)
  next hn => rw [gen_diag h hn,smul_zero]

end Pauli
end Kitaev
