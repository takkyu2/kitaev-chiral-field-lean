module

public import Chiral.EvenParity
public import Chiral.EvenSplit
public import Chiral.SeedBounds

/-!
# All local moments of the homogeneous even corrections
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

def evenCost₂ (n : ℕ) := 4*biBill cutEnergy 9 n 3000
def evenCost₃ (n : ℕ) := 9*triBill cutEnergy 9 n 3000

theorem two_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (t : View) (ht : 16 < t.side) (n : ℕ) :
    Envelope t.center n (evenTwo x y J h t) (evenCost₂ n * u^2) 1 := by
  have he (α : Kind) : Envelope t.center n ((coeff J h α)^2 • pairJet x y α t)
      (u^2*biBill cutEnergy 9 n 3000) 1 := by
    have hv := bicom_env hx hy cutEnergy_pos (sprout_piece t α) (spread_piece t α ht) n
    apply (hv.real _).mono zero_le_one _ le_rfl
    rw [abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu.charge α) _) hv.nn
  apply (env_univ he).mono zero_le_one _ le_rfl
  apply le_of_eq
  rw [show Fintype.card Kind = 4 by simp [Kind,Axis],evenCost₂]
  push_cast
  ring

theorem three_env (hx : Near x) (hy : Near y) (hu : Weak J h u)
    (t : View) (ht : 16 < t.side) (n : ℕ) :
    Envelope t.center n (evenThree x y J h t) (evenCost₃ n * u^3) 1 := by
  have he (α β γ : Kind) : Envelope t.center n (tripleJet x y α β γ t)
      (triBill cutEnergy 9 n 3000) 1 :=
    tricom_env hx hy cutEnergy_pos (sprout_piece t α) (spread_piece t β ht)
      (spread_piece t γ ht) n
  have hf (a : Axis) : Envelope t.center n ((J*(h a)^2) • mixedJet x y a t)
      (u^3*(3*triBill cutEnergy 9 n 3000)) 1 := by
    have hg := ((he none a a).add (he a none a)).add (he a a none)
    apply (hg.real _).mono zero_le_one _ le_rfl
    rw [abs_mul,abs_pow]
    have hm : |J| * |h a|^2 ≤ u^3 := by
      rw [pow_succ' u 2]
      exact mul_le_mul hu.1 (pow_le_pow_left₀ (abs_nonneg _) (hu.2 _) 2)
        (by positivity) hu.nn
    apply (mul_le_mul_of_nonneg_right hm hg.nn).trans_eq
    ring
  apply (env_univ hf).mono zero_le_one _ le_rfl
  apply le_of_eq
  rw [show Fintype.card Axis = 3 by simp [Axis],evenCost₃]
  push_cast
  ring

theorem two_local (hx : Near x) (hy : Near y) (hu : Weak J h u) (n : ℕ) :
    Localized (evenTwo x y J h) n (evenCost₂ n * u^2) :=
  (eventually_large 17).mono fun t ht => two_env hx hy hu t ht n

theorem three_local (hx : Near x) (hy : Near y) (hu : Weak J h u) (n : ℕ) :
    Localized (evenThree x y J h) n (evenCost₃ n * u^3) :=
  (eventually_large 17).mono fun t ht => three_env hx hy hu t ht n

theorem two_sound (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Sound x y (evenTwo x y J h) (node x y (evenTwo x y J h)) :=
  ((echo_two hx hy J h).standard hx hy).sound hx hy (m := 0) (two_local hx hy hu 6)

theorem three_sound (hx : Near x) (hy : Near y) (hu : Weak J h u) :
    Sound x y (evenThree x y J h) (node x y (evenThree x y J h)) :=
  ((echo_three hx hy J h).standard hx hy).sound hx hy (m := 0) (three_local hx hy hu 6)

end PlaneSpin
end Kitaev
