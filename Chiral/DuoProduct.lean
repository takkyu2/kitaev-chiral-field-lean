module

public import Chiral.Duo

/-!
# Bounded linear maps, products and sums on paired volumes
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter PlaneSpin Frequency
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {x y κ a b c r u v e ε : ℝ} {p q : Tile} {i : Strip}
variable {d : Duo} {A B X Y : Items d} {F : Tests d}

abbrev Maps (d : Duo) := (n : ℕ) → (z : Bool) → Obs (d.t n z).side →ₗ[ℂ] Obs (d.t n z).side
def acts (S : Maps d) (A : Items d) : Items d := fun n z => S n z (A n z)
def mapTest (S : Maps d) (F : Tests d) : Tests d := fun n z => (F n z).comp (S n z)
def Moderate (S : Maps d) := ∃ c : ℝ, 0 ≤ c ∧ ∀ n z X, ‖S n z X‖ ≤ c*‖X‖

variable {S : Maps d}

theorem Matches.acts (ha : Matches A) (hs : Moderate S)
    (hw : ∀ l, Matches (acts S (letters d l))) : Matches (acts S A) := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨a,ha',hua⟩ := ha.bound
  refine ⟨⟨c*a,by positivity,fun n z =>
    (hs n z _).trans (mul_le_mul_of_nonneg_left (hua n z) hc)⟩,?_⟩
  intro F hf
  obtain ⟨b,hb,hfb⟩ := hf.1
  apply ha.test (F := mapTest S F)
  refine ⟨⟨b*c,by positivity,fun n z X => (hfb n z _).trans ?_⟩,fun l => (hw l).test hf⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs n z X) hb

def leftMap (A : Items d) : Maps d := fun n z => LinearMap.mulLeft ℂ (A n z)
def rightMap (A : Items d) : Maps d := fun n z => LinearMap.mulRight ℂ (A n z)

theorem Bounded.left (h : Bounded A) : Moderate (leftMap A) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun n z X => (norm_mul_le (A n z) X).trans
    (mul_le_mul_of_nonneg_right (h n z) (norm_nonneg _))⟩

theorem Bounded.right (h : Bounded A) : Moderate (rightMap A) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,fun n z X => (norm_mul_le X (A n z)).trans ?_⟩
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (h n z) (norm_nonneg _)

theorem Matches.mul (ha : Matches A) (hb : Matches B) : Matches (A*B) := by
  apply hb.acts ha.bound.left
  intro l
  apply ha.acts (letters_match d l).bound.right
  intro r
  change Matches (letters d r * letters d l)
  rw [← letters_append]
  exact letters_match _ _

theorem Matches.comm (ha : Matches A) (hb : Matches B) :
    Matches (fun n z => bracket (A n z) (B n z)) :=
  (ha.mul hb).sub (hb.mul ha)

theorem sum_matches {ι : Type} {s : Finset ι} {A : ι → Items d}
    (h : ∀ i ∈ s, Matches (A i)) : Matches (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_match d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem sum_point {ι : Type} {s : Finset ι} {A : ι → Items d}
    (h : ∀ i ∈ s, Matches (A i)) : Matches (fun n z => ∑ i ∈ s, A i n z) := by
  have he : (fun n z => ∑ i ∈ s, A i n z) = ∑ i ∈ s, A i := by
    funext n z
    simp [Finset.sum_apply]
  rw [he]
  exact sum_matches h

end SpinLimit
end Kitaev
