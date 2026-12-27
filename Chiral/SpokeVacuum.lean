module

public import Chiral.SpokeInverse

/-!
# Empty orthogonal channel and invariance under a family of commutators
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {ι : Type} {D : ι → Op d}

/-- Columns annihilated by the adjoints of all the creators in a family. -/
def absent (D : ι → Op d) : Submodule ℂ (Op d) where
  carrier := {X | ∀ i, star (D i)*X = 0}
  zero_mem' _ := mul_zero _
  add_mem' := by
    intro X Y h k i
    rw [mul_add,h i,k i,zero_add]
  smul_mem' := by
    intro t X h i
    rw [Matrix.mul_smul,h i,smul_zero]

theorem mem_iff : X ∈ absent D ↔ ∀ i, star (D i)*X = 0 := Iff.rfl

theorem anticommutes (h : ∀ i, star (D i)*A + A*star (D i) = 0) :
    Preserves (absent D) A := by
  intro X hx
  rw [mem_iff] at hx ⊢
  intro i
  rw [← mul_assoc,eq_neg_of_add_eq_zero_left (h i),neg_mul,mul_assoc,hx i,mul_zero,neg_zero]

theorem commutes (h : ∀ i, Commute (star (D i)) A) : Preserves (absent D) A := by
  intro X hx
  rw [mem_iff] at hx ⊢
  intro i
  rw [← mul_assoc,(h i).eq,mul_assoc,hx,mul_zero]

theorem commutators (ht : star T = T) (h : ∀ i, ∃ j, T * D i - D i * T = D j) :
    Preserves (absent D) T := by
  intro X hx
  rw [mem_iff] at hx ⊢
  intro i
  obtain ⟨j,hj⟩ := h i
  have hs := congrArg star hj
  rw [star_sub,star_mul,star_mul,ht,sub_eq_iff_eq_add] at hs
  rw [← mul_assoc,hs,add_mul,mul_assoc T,hx i,hx j,mul_zero,add_zero]

theorem skew (h : ∀ i, D i * A + A * D i = 0) : Preserves (absent D) (star A) := by
  apply anticommutes
  intro i
  have hv := congrArg star (h i)
  rwa [star_add,star_mul,star_mul,star_zero,add_comm] at hv

end Defect.Spokes
end Kitaev
