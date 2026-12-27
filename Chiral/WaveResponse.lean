module

public import Chiral.ConeColumns
public import Chiral.SpinChannel

/-!
# Unnormalized quadratic responses at the four nodal waves
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

open scoped Kronecker
set_option synthInstance.maxSize 1024

variable {X P : Obs L} {m : ℝ}

def response (k : Gauge L) (x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) (P X : Obs L)
    (a b c d : Bool) :=
  mean (plus P) (contract (gamma leg) (wavePin k x₀ y₀ p s c d) 1
    (contract (gamma leg) (wavePin k x₀ y₀ p s a b) 0 (input k p X)))

def AtNodes (k : Gauge L) (x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) (P X : Obs L) (m : ℝ) :=
  ∀ a b c d, ‖response k x₀ y₀ p s P X a b c d‖ ≤ m

theorem wave_nonzero (hx : Near x₀) (hy : Near y₀)
    (k : Gauge L) (p : Cell L) (s : ℕ) (a b : Bool) :
    1 ≤ length (wavePin k x₀ y₀ p s a b) := by
  let i : Pin L := if b then .inr p else .inl p
  have hi : i ∈ pins p s ∧ color i = b := by
    cases b <;> simp [mem_pins,i,Patch.cell,color]
  have he := apex_spec hx hy a
  have ht := Finset.single_le_sum
    (f := fun j => ‖wavePin k x₀ y₀ p s a b j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)
  rw [← length_sq,wavePin,ite_eq_left hi,waveAt_unit _ _ _ _ he.1 he.2.1,one_pow] at ht
  nlinarith only [ht,length_nonneg (wavePin k x₀ y₀ p s a b)]

theorem AtNodes.nn (h : AtNodes k x₀ y₀ p s P X m) : 0 ≤ m :=
  (norm_nonneg _).trans (h false false false false)

theorem AtNodes.nodal (h : AtNodes k x₀ y₀ p s P X m) (hx : Near x₀) (hy : Near y₀) :
    Nodal (gamma leg) (plus P) (input k p X) (WaveTest k x₀ y₀ p s) m := by
  rintro v ⟨a,b,rfl⟩ w ⟨c,d,rfl⟩
  apply (h a b c d).trans
  rw [mul_assoc]
  exact le_mul_of_one_le_right h.nn (one_le_mul_of_one_le_of_one_le
    (wave_nonzero hx hy _ _ _ _ _) (wave_nonzero hx hy _ _ _ _ _))

end Soft
end Kitaev
