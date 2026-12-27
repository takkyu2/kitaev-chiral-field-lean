module

public import Chiral.TunedLocal

/-!
# Vanishing of every limiting nodal test on the tuned interactions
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

theorem blur_sum (x y : ℝ) (A B : Family) :
    blur x y (A+B) = blur x y A + blur x y B := by
  funext t
  simp only [blur,relocate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add,smul_sub]
  abel

theorem blur_scalar (x y : ℝ) (z : ℂ) (A : Family) :
    blur x y (z • A) = z • blur x y A := by
  funext t
  simp only [blur,relocate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add,smul_sub,
    smul_comm z]

theorem silent₂ (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Sound x y (blur x y (residual₂ x y J h)) 0 := by
  have ht := two_sound hx hy hu
  exact ht.tune hx hy (actual_even_two _ _ _ _)
    (ht.even_diag hx hy (actual_even_two _ _ _ _) (echo_two hx hy _ _) (two_local hx hy hu 6))
    (ready₂ hx hy hu 6).localize

theorem silent_odd (hx : Near x) (hy : Near y) :
    Sound x y (blur x y (removeOdd x y)) 0 :=
  (star_sound hx hy cutEnergy_pos).chiral hx hy (star_actual _ _ _) (star_odd hx hy)
    (Eventually.of_forall fun t => odd_env hx hy t 6)

theorem silent₃ (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Sound x y (blur x y (residual₃ x y J h)) 0 := by
  have ht := three_sound hx hy hu
  have ha : Sound x y (blur x y (removeEven x y (evenThree x y J h))) 0 :=
    ht.tune hx hy (actual_even_three _ _ _ _)
      (ht.even_diag hx hy (actual_even_three _ _ _ _) (echo_three hx hy _ _) (three_local hx hy hu 6))
      ((eventually_large 17).mono fun t ht => even₃_env hx hy hu t ht 6)
  have he := ha.add ((silent_odd hx hy).smul (Coupled.product h))
  rw [smul_zero,add_zero] at he
  rw [residual₃,blur_sum,blur_scalar]
  exact he

end PlaneSpin
end Kitaev
