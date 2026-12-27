module

public import Chiral.SeedFirst
public import Chiral.LocalTail
public import Chiral.FourthRange

/-!
# Hermitian cell decomposition of a fixed-order rapid interaction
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

theorem rapid_cells {f : ℕ → ℝ} (hx : Rapid X f) (n : ℕ) :
    Scale.Small 1 n X (2*f n) := by
  obtain ⟨ι,S,F,r,b,rfl,hl,hc⟩ := hx
  unfold Layer at hl
  choose! V he hv using hl
  refine ⟨fun p => ∑ j ∈ S, V j p,?_,?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj => he j hj
  intro p
  rw [Nat.cast_one]
  apply (Envelope.sum (S := S) (fun j hj => fixed_piece (hv j hj p) n)).mono zero_le_one _ le_rfl
  simpa only [Finset.mul_sum,mul_assoc] using
    mul_le_mul_of_nonneg_left (hc n) (by norm_num : (0:ℝ) ≤ 2)

theorem _root_.Kitaev.Scale.Envelope.adjoint (hx : Envelope p n X d 1) :
    Envelope p n (star X) d 1 := by
  refine ⟨by rw [norm_star]; exact hx.norm,fun r => ?_⟩
  have he : loss (p,false) r (star X) = star (loss (p,false) r X) := by
    change star X - Propagation.cut _ _ (star X) = star (X - Propagation.cut _ _ X)
    rw [star_sub,(cut_spec _ _ _).2.2.2]
  rw [he,norm_star]
  exact hx.tail r

def realPart (X : Obs L) := (1/2:ℝ) • (X+star X)

omit [NeZero L] in
theorem realPart_herm (X : Obs L) : (realPart X).IsHermitian := by
  apply herm_real
  change star _ = _
  rw [star_add,star_star,add_comm]

theorem realPart_env (hx : Envelope p n X d 1) : Envelope p n (realPart X) d 1 := by
  apply ((hx.add hx.adjoint).real _).mono zero_le_one _ le_rfl
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

theorem herm_cells (hh : X.IsHermitian) (hx : Scale.Small 1 n X d) :
    ∃ G : Cell L → Obs L, X = ∑ p, G p ∧
      (∀ p, (G p).IsHermitian) ∧ ∀ p, Envelope p n (G p) d 1 := by
  obtain ⟨F,rfl,hF⟩ := hx
  simp only [Nat.cast_one] at hF
  refine ⟨fun p => realPart (F p),?_,fun _ => realPart_herm _,fun _ => realPart_env (hF _)⟩
  simp only [realPart,← Finset.smul_sum,Finset.sum_add_distrib,← star_sum,hh.star_eq]
  module

end PlaneSpin
end Kitaev
