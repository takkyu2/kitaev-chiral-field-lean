module

public import Chiral.SeedBounds
public import Chiral.EvenParity

/-!
# Uniform size and flux cancellation before applying the first filter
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

theorem seed_herm (s : Cell L → ℝ) (p : Cell L) (α : Kind) :
    (seed s p α).IsHermitian := by
  cases α with
  | none => exact herm_real (other_herm _) _
  | some a => exact (herm_real (σ_hermitian _ _) _).add (herm_real (σ_hermitian _ _) _)

theorem linear_herm (s : Cell L → ℝ) (J : ℝ) (h : Triple) (p : Cell L) :
    (linearAt s J h p).IsHermitian :=
  herm_sum fun α => herm_real (seed_herm _ _ α) _

theorem seed_off (hl : Even L) (s : Cell L → ℝ) (p : Cell L) (α : Kind) :
    flat L * seed s p α * flat L = 0 := by
  obtain ⟨μ,hp,_⟩ := isolate_seed hl s p α
  exact mask_kill hp

theorem linear_off (hl : Even L) (s : Cell L → ℝ) (J : ℝ) (h : Triple) (p : Cell L) :
    flat L * linearAt s J h p * flat L = 0 := by
  simp only [linearAt,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    seed_off hl,smul_zero,Finset.sum_const_zero]

theorem seed_piece (hs : ∀ q, rad p q ≤ 1 → |s q| ≤ v) (α : Kind) :
    Piece (p,false) 1 (seed s p α) (9*v) := by
  have hv := (abs_nonneg _).trans (hs p (by simp))
  cases α with
  | none =>
    apply ((other_piece _).real _).mono
    linarith [hs p (by simp)]
  | some a =>
    have hp := Piece.single (i := (p,false)) (r := 1) (p,false) a (by simp)
    have hq := Piece.single (i := (p,false)) (r := 1) (p+offset L a,true) a (offset_rad p a)
    apply ((hp.real _).add (hq.real _)).mono
    linarith [hs p (by simp),hs _ (offset_rad p a)]

theorem linear_piece_at (hu : Weak J h u) (hs : ∀ q, rad p q ≤ 1 → |s q| ≤ v) :
    Piece (p,false) 1 (linearAt s J h p) (36*u*v) := by
  have he (α : Kind) : Piece (p,false) 1 (coeff J h α • seed s p α) (u*(9*v)) :=
    ((seed_piece hs α).real _).mono
      (mul_le_mul_of_nonneg_right (hu.charge α) (seed_piece hs α).nonneg)
  apply (sum_piece (S := Finset.univ) (fun α _ => he α)).mono
  rw [Finset.card_univ,show Fintype.card Kind = 4 by simp [Kind,Axis]]
  push_cast
  exact le_of_eq (by ring)

omit [NeZero L] in
theorem slow_abs (hs : Thermal.Slow s) (p : Cell L) : |s p| ≤ 1 := by
  rw [abs_of_nonneg (hs.1 p).1]
  exact (hs.1 p).2

theorem linear_piece (hu : Weak J h u) (hs : Thermal.Slow s) (p : Cell L) :
    Piece (p,false) 1 (linearAt s J h p) (36*u) := by
  simpa only [mul_one] using linear_piece_at (p := p) hu (fun q _ => slow_abs hs q)

def firstSum (s : Cell L → ℝ) (J : ℝ) (h : Triple) := ∑ p, linearAt s J h p

theorem first_layer (hu : Weak J h u) (hs : Thermal.Slow s) :
    Layer (firstSum s J h) 1 (36*u) := ⟨linearAt s J h,rfl,linear_piece hu hs⟩

theorem first_herm (s : Cell L → ℝ) (J : ℝ) (h : Triple) :
    (firstSum s J h).IsHermitian := herm_sum (linear_herm _ _ _)

theorem first_off (hl : Even L) (s : Cell L → ℝ) (J : ℝ) (h : Triple) :
    flat L * firstSum s J h * flat L = 0 := by
  simp only [firstSum,Finset.mul_sum,Finset.sum_mul,linear_off hl,Finset.sum_const_zero]

end PlaneSpin
end Kitaev
