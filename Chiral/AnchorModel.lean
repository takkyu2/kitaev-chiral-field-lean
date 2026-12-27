module

public import Chiral.RawMatch

/-!
# A common comparison interaction with vanishing soft tests
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled Propagation Scale
variable {a₁ a₂ a₃ : Bit} {μ : Cell L → Bit} {A B C : Family} {s : Cell L → ℝ}
variable {J κ : ℝ} {h : Triple}

def comparison (x y J : ℝ) (h : Triple) (s : Cell L → ℝ) :=
  amplitude s 2 (layout (blur x y (residual₂ x y J h)) L) +
  amplitude s 3 (layout (blur x y (residual₃ x y J h)) L)

def compareFee₂ (n : ℕ) := blurCost n * resFee₂ n
def compareFee₃ (n : ℕ) := blurCost n * resFee₃ n
def compareFee (n : ℕ) := compareFee₂ n + compareFee₃ n

theorem compare₂ (hx : Near x) (hy : Near y) (hu : Weak J h u) (n : ℕ) :
    Ready (blur x y (residual₂ x y J h)) n (compareFee₂ n*u^2) := by
  rw [compareFee₂,mul_assoc]
  exact (ready₂ hx hy hu _).blur hx hy

theorem compare₃ (hx : Near x) (hy : Near y) (hu : Weak J h u) (hv : u ≤ 1) (n : ℕ) :
    Ready (blur x y (residual₃ x y J h)) n (compareFee₃ n*u^2) := by
  intro t ht
  apply ((ready₃ hx hy hu n).blur hx hy t ht).mono zero_le_one _ le_rfl
  rw [compareFee₃,← mul_assoc]
  have he : 0 ≤ blurCost n := by
    unfold blurCost
    linarith [shiftFee_ge n]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.nn hv (by decide : 2 ≤ 3))
    (mul_nonneg he (resFee₃_nn n))

theorem comparison_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (hv : u ≤ 1) (hs : Thermal.Slow s) (hL : 16 < L) (p : Cell L) (n : ℕ) :
    Envelope p n (comparison x y J h s p) (compareFee n*u^2) 1 := by
  rw [compareFee,add_mul]
  exact ((compare₂ hx hy hu n ⟨L,p,false⟩ hL).shrink (time_power hs p 2)).add
    ((compare₃ hx hy hu hv n ⟨L,p,false⟩ hL).shrink (time_power hs p 3))

def compareError := 5*adjustedError + (128*2*resFee₂ 0 + 128*3*resFee₃ 0)

theorem compare_error (hx : Near x) (hy : Near y) (hu : Weak J h 1)
    (hs : Thermal.Slow s) (hl : Even L) (hL : 16 < L) (p : Cell L) :
    FlatError (cellBlur x y (adjusted x y J h s) p) (comparison x y J h s p) compareError := by
  have ha (q : Cell L) : ‖layout (residual₂ x y J h) L q‖ ≤ resFee₂ 0 := by
    simpa only [layout,one_pow,mul_one] using (ready₂ hx hy hu 0 ⟨L,q,false⟩ hL).norm
  have hb (q : Cell L) : ‖layout (residual₃ x y J h) L q‖ ≤ resFee₃ 0 := by
    simpa only [layout,one_pow,mul_one] using (ready₃ hx hy hu 0 ⟨L,q,false⟩ hL).norm
  apply (error_blur hx hy (adjust_error hx hy hu hs hl hL) p).step
  rw [fixedAt,blur_add,comparison,blur_layout,blur_layout]
  have ht := (error_freeze hx hy hs ha p 2).plus (error_freeze hx hy hs hb p 3)
  simpa only [Pi.add_apply,Nat.cast_ofNat] using ht

end PlaneSpin
end Kitaev
