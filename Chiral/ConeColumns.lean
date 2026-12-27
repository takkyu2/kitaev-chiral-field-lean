module

public import Chiral.ConeRows
public import Chiral.OrbitWave

/-!
# The four tests on the input ball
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

def wavePin (k : Gauge L) (x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) (a b : Bool) (j : Pin L) :=
  if j ∈ pins p s ∧ color j = b then
    waveAt k p s (apex x₀ y₀ a).1 (apex x₀ y₀ a).2 (Patch.cell j) else 0

def WaveTest (k : Gauge L) (x₀ y₀ : ℝ) (p : Cell L) (s : ℕ) (v : Pin L → ℂ) :=
  ∃ a b, v = wavePin k x₀ y₀ p s a b

theorem wave_pin_norm (hx : Near x₀) (hy : Near y₀)
    (k : Gauge L) (p : Cell L) (s : ℕ) (a b : Bool) :
    length (wavePin k x₀ y₀ p s a b) ≤ 3*((s:ℝ)+1) := by
  have he := apex_spec hx hy a
  apply length_bound (by positivity)
  have hh (i : Pin L) : ‖wavePin k x₀ y₀ p s a b i‖^2 ≤ if i ∈ pins p s then (1:ℝ) else 0 := by
    rw [wavePin]
    split
    next h => rw [waveAt_unit _ _ _ _ he.1 he.2.1,ite_eq_left h.1,one_pow]
    split <;> norm_num
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one]
  apply (card_pins p s).trans
  unfold area
  nlinarith only [sq_nonneg ((s:ℝ)+1)]

def extent (p : Cell L) (s : ℕ) (a : Bool) (j : Pin L) :=
  min (2*s) (if a then (off p (Patch.cell j) s).2 else (off p (Patch.cell j) s).1)

omit [NeZero L] in
theorem extent_le (p : Cell L) (s : ℕ) (a : Bool) (j : Pin L) :
    extent p s a j ≤ 2*s := min_le_left _ _

theorem extent_eq (hj : j ∈ pins p s) :
    extent p s false j = (off p (Patch.cell j) s).1 ∧
    extent p s true j = (off p (Patch.cell j) s).2 := by
  have he := max_le_iff.mp ((mem_pins j).mp hj)
  exact ⟨min_eq_right (offset_le he.1),min_eq_right (offset_le he.2)⟩

end Soft
end Kitaev
