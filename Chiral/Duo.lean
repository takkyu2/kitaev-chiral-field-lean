module

public import Chiral.LocalPoincare

/-!
# Paired volume limits and transfer through arbitrary bounded tests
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

structure Duo where
  t : ℕ → Bool → View
  front : ∀ n z, (t n z).flip = false
  big : ∀ n z, 2 ≤ (t n z).side
  grows : ∀ z, Tendsto (fun n => (t n z).side) atTop atTop

abbrev Items (d : Duo) := (n : ℕ) → (z : Bool) → Obs (d.t n z).side
abbrev Tests (d : Duo) := (n : ℕ) → (z : Bool) → Obs (d.t n z).side →ₗ[ℂ] ℂ

def letters (d : Duo) (l : List Letter) : Items d := fun n z => (d.t n z).op l

variable {d : Duo} {A B X Y : Items d} {F : Tests d}

def deltaTest (F : Tests d) (A : Items d) (n : ℕ) :=
  F n false (A n false) - F n true (A n true)

def Limited (F : Tests d) := ∃ c : ℝ, 0 ≤ c ∧ ∀ n z X, ‖F n z X‖ ≤ c * ‖X‖
def Bounded (A : Items d) := ∃ a : ℝ, 0 ≤ a ∧ ∀ n z, ‖A n z‖ ≤ a
def Agrees (F : Tests d) := Limited F ∧
  ∀ l, Tendsto (deltaTest F (letters d l)) atTop (𝓝 0)
def Transfers (A : Items d) :=
  ∀ ⦃F : Tests d⦄, Agrees F → Tendsto (deltaTest F A) atTop (𝓝 0)
structure Matches (A : Items d) : Prop where
  bound : Bounded A
  test : Transfers A

theorem letters_match (d : Duo) (l : List Letter) : Matches (letters d l) :=
  ⟨⟨1,zero_le_one,fun n z => PlaneSpin.norm_word l (d.t n z)⟩,fun _ h => h.2 l⟩

theorem letters_append (d : Duo) (l r : List Letter) :
    letters d (l++r) = letters d l * letters d r :=
  funext fun n => funext fun z => (d.t n z).op_append _ _

theorem one_match (d : Duo) : Matches (1 : Items d) := letters_match d []

theorem zero_match (d : Duo) : Matches (0 : Items d) := by
  refine ⟨⟨0,le_rfl,by simp⟩,?_⟩
  intro F _
  unfold deltaTest
  simp

theorem Matches.add (ha : Matches A) (hb : Matches B) : Matches (A+B) := by
  obtain ⟨a,ha',hua⟩ := ha.bound
  obtain ⟨b,hb',hub⟩ := hb.bound
  refine ⟨⟨a+b,by positivity,fun n z =>
    (norm_add_le _ _).trans (add_le_add (hua n z) (hub n z))⟩,?_⟩
  intro F hf
  have he : deltaTest F (A+B) = deltaTest F A + deltaTest F B := by
    ext n : 1
    simp only [deltaTest,Pi.add_apply,map_add]
    abel
  rw [he]
  have hh := (ha.test hf).add (hb.test hf)
  rw [add_zero] at hh
  exact hh

def times (q : ℕ → ℂ) (A : Items d) : Items d := fun n z => q n • A n z

theorem Matches.times {q : ℕ → ℂ} (ha : Matches A) (hu : ∀ n, ‖q n‖ ≤ u) :
    Matches (times q A) := by
  obtain ⟨a,ha',hua⟩ := ha.bound
  have h₀ := (norm_nonneg _).trans (hu 0)
  refine ⟨⟨u*a,by positivity,fun n z => ?_⟩,?_⟩
  · rw [SpinLimit.times,norm_smul]
    exact mul_le_mul (hu n) (hua n z) (norm_nonneg _) h₀
  intro F hf
  have he : deltaTest F (SpinLimit.times q A) = fun n => q n * deltaTest F A n := by
    funext n
    simp [deltaTest,SpinLimit.times,mul_sub]
  rw [he]
  apply squeeze_zero_norm (fun n => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _)))
  simpa using (ha.test hf).norm.const_mul u

theorem Matches.smul (ha : Matches A) (w : ℂ) : Matches (w • A) :=
  ha.times (q := fun _ => w) (u := ‖w‖) fun _ => le_rfl

theorem Matches.sub (ha : Matches A) (hb : Matches B) : Matches (A-B) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

end SpinLimit
end Kitaev
