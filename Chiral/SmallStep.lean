module

public import Chiral.LocalDrift

/-!
# Uniform budgets for changes confined to a prescribed region
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

open Paths Propagation
variable {L : ℕ} [NeZero L] {i j : Site L} {R V W : Obs L} {D : Frame (Space L)}

variable {n : ℕ}
variable {C : Obs L → Prop}

def Safe (C : Obs L → Prop) (i : Site L) (n : ℕ) :=
  ∀ A, Local i n A → ∀ B, C B → Commute A B

def Change (C : Obs L → Prop) (n : ℕ) (W : Obs L) (a : ℝ) :=
  ∃ T : Cell L → Obs L, W = ∑ p, T p ∧ ∀ p,
    Piece (p,false) 1 (T p) a ∧ (T p).IsHermitian ∧ (T p = 0 ∨ Safe C (p,false) n)

theorem Change.layer (h : Change C n W a) : Layer W 1 a := by
  obtain ⟨T,he,hT⟩ := h
  exact ⟨T,he,fun p => (hT p).1⟩

def big (a v : ℝ) (n L : ℕ) := (1 + 2 * exp (2*width (v+1) n))*L^2*a
def small (a v g : ℝ) (n L : ℕ) :=
  (3*L^2*a + 32*L^6*a^2) * exp (-(exponent (v+1) g*n))

theorem big_ge (v : ℝ) (n L : ℕ) (ha : 0 ≤ a) : L^2*a ≤ big a v n L := by
  unfold big
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem big_move (v : ℝ) (n L : ℕ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (L:ℝ)^2 * (2*(a*t)*exp (2*width (v+1) n)) ≤ big a v n L * t := by
  unfold big
  nlinarith only [show 0 ≤ (L:ℝ)^2*a*t by positivity]

theorem sum_cost {A : Cell L → Obs L} (h : ∀ p, ‖A p‖ ≤ b) :
    ‖∑ p, A p‖ ≤ (L:ℝ)^2 * b := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun p _ => h p)).trans_eq
  simp [Cell,nsmul_eq_mul,sq]

theorem drift_sum (H : Op d) (F : Frame d) (b : ℝ)
    {ι : Type} [Fintype ι] (T : ι → Op d) :
    drift H F b (∑ i, T i) = ∑ i, drift H F b (T i) := by
  simp only [drift,act,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end Thermal
end Kitaev
