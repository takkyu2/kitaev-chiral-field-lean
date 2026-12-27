module

public import Chiral.BandMoment

/-!
# A small integer-polynomial checker for a Stieltjes bound
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Coeff
abbrev Vector := List ℤ

def ev (x : ℝ) : Vector → ℝ
  | [] => 0
  | a :: p => a + x * ev x p

def scale (n : ℤ) : Vector → Vector
  | [] => []
  | a :: p => (n*a) :: scale n p

def plus : Vector → Vector → Vector
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def times (q : Vector) : Vector → Vector
  | [] => []
  | a :: p => plus (scale a q) (0 :: times q p)

def nn : Vector → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nn p

def under (p q : Vector) := nn (plus q (scale (-1) p))

def linear (d : ℤ) : Vector → Vector
  | [] => [1]
  | a :: v =>
    let p := linear d v
    plus (scale (a*a) p) (0 :: scale (d*d) p)

theorem ev_scale (x : ℝ) (n : ℤ) (p : Vector) : ev x (scale n p) = n * ev x p := by
  induction p with
  | nil => simp [ev,scale]
  | cons a p ih => rw [scale,ev,ev,ih,Int.cast_mul]; ring

theorem ev_plus (x : ℝ) (p q : Vector) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,plus]
    | cons b q => rw [plus,ev,ev,ev,ih,Int.cast_add]; ring

theorem ev_times (x : ℝ) (p q : Vector) : ev x (times p q) = ev x p * ev x q := by
  induction q with
  | nil => simp [ev,times]
  | cons a q ih => rw [times,ev_plus,ev,ev,ih,ev_scale,Int.cast_zero]; ring

theorem ev_nn {x : ℝ} (hx : 0 ≤ x) {p : Vector} (hp : nn p = true) : 0 ≤ ev x p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [nn,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [ev]
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hx (ih hp.2))

theorem ev_under {x : ℝ} (hx : 0 ≤ x) {p q : Vector} (hp : under p q = true) :
    ev x p ≤ ev x q := by
  have hh := ev_nn hx hp
  rw [ev_plus,ev_scale,Int.cast_neg,Int.cast_one] at hh
  linarith

theorem ev_linear (x : ℝ) (d : ℤ) (a : ℤ) (p : Vector) :
    ev x (linear d (a :: p)) = ((a:ℝ)^2 + x*(d:ℝ)^2) * ev x (linear d p) := by
  rw [linear,ev_plus,ev,Int.cast_zero,ev_scale,ev_scale,Int.cast_mul,Int.cast_mul]
  ring

end Coeff
end Defect
end Kitaev
