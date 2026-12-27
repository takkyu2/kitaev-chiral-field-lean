module

public import Chiral.UniformFilter
public import Chiral.WatchCost

/-!
# Exact local strength of a kinetic change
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

open Propagation Scale
variable {A B C : Family} {s : ℕ} {c e : ℝ}

variable {J K : Obs L} {a₀ b₀ t t' δ : ℝ}

def stepSize (x y a b : ℝ) := |x-a|+|y-b|

theorem step_nn (x y a b : ℝ) : 0 ≤ stepSize x y a b := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem bare_change (L : ℕ) [NeZero L] (x y a b : ℝ) :
    exactH L x y 0 - exactH L a b 0 = spinH (exchange x y - exchange a b) 0 0 0 L := by
  simp only [exactH,spinH,Kitaev.H,Pi.sub_apply,Complex.ofReal_sub,sub_smul,
    Finset.sum_sub_distrib,Complex.ofReal_zero,zero_smul,Pi.zero_apply,Finset.sum_const_zero,
    add_zero,sub_zero]
  abel

theorem bare_price (x y a b : ℝ) :
    Propagation.strength (exchange x y - exchange a b) 0 0 0 = stepSize x y a b := by
  simp [stepSize,Propagation.strength,exchange,Axis,Fin.sum_univ_three]

theorem layer_small (hh : Layer H 1 d) (n : ℕ) : Scale.Small 1 n H (2*d) := by
  obtain ⟨T,he,hy⟩ := hh
  exact ⟨T,he,fun p => Envelope.of_ball (hy p).loc le_rfl (hy p).size⟩

theorem change_small (L : ℕ) [NeZero L] (x y a b : ℝ) (n : ℕ) :
    Scale.Small 1 n (exactH L x y 0 - exactH L a b 0) (2*stepSize x y a b) := by
  rw [bare_change,← bare_price]
  exact layer_small (spin_layer _ _ _ _ _) n

end PlaneSpin
end Kitaev
