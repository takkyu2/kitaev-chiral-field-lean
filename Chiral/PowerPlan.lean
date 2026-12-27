module

public import Chiral.GrowthOrder

/-!
# A finite hierarchy of energies and lengths
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {L N n l j k : ℕ} {a b c x y κ : ℝ}

/-- R = (last+1) * hop fixes the order of the mass. A is the order
available for the microscopic perturbation and T the target relative accuracy. -/
structure Plan where
  last : ℕ
  hop : ℕ
  A : ℕ
  T : ℕ
  target : 1 ≤ T
  step : 20000 + (last+2) * (200*(last+2)) ≤ hop
  lower : 3*A ≤ (last+1)*hop
  margin : (last+1)*hop+20*hop+T ≤ 4*A

namespace Plan
variable (P : Plan)

def R := (P.last+1)*P.hop
def tax := 100*(P.last+2)
def depth (j : ℕ) := j*P.hop
def cutoff (j : ℕ) : ℤ := -((P.depth j:ℤ)+1)
def box (j : ℕ) := P.depth j+10*j+10
def space (j : ℕ) := P.depth j+10*j+12
def ballast (j : ℕ) := 2*j+2
def linear (j : ℕ) : ℤ := 512-2*(P.A:ℤ)+3*P.cutoff j
def error (j : ℕ) : ℤ := 7*(P.hop:ℤ)+↑(j*P.tax)-4*(P.A:ℤ)+2*P.cutoff j
def total (j : ℕ) : ℤ := max (P.linear j) (P.error j)
def m := 16*(P.R+10*P.last+128)
def D := 4*(P.R+2)

def energy (N j : ℕ) := power N (P.cutoff j)
def radius (N j : ℕ) := N^P.box j
def length (N j : ℕ) := power N (P.space j)
def weight (N j : ℕ) := power N (P.total j)
def rest (N j : ℕ) := power N (P.error j)
def price (N j : ℕ) := ((j:ℝ)+1)*power N (-(P.T:ℤ))
def source (N : ℕ) := power N (100-2*(P.A:ℤ))
def gapError (N : ℕ) := power N (100-4*(P.A:ℤ))

theorem hop_large : 20000 ≤ P.hop := (Nat.le_add_right _ _).trans P.step

theorem tax_limit (hj : j ≤ P.last+2) : 10000+j*P.tax ≤ P.hop := by
  have hh := Nat.mul_le_mul_right P.tax hj
  have hn : P.tax ≤ 200*(P.last+2) := by unfold tax; omega
  exact le_trans (Nat.add_le_add (by norm_num : 10000 ≤ 20000)
    (hh.trans (Nat.mul_le_mul_left _ hn))) P.step

theorem many : P.last+2 ≤ P.hop := by
  have hh := P.tax_limit (le_refl _)
  have hv : 0 < P.tax := by unfold tax; omega
  exact (Nat.le_mul_of_pos_right _ hv).trans (le_trans (Nat.le_add_left _ _) hh)

theorem room : P.R+20*P.hop+P.T ≤ 4*P.A := P.margin
theorem strong : 20*P.hop+P.T ≤ P.A := by have := P.lower; have := P.margin; omega

theorem depth_next (j : ℕ) : P.depth (j+1) = P.depth j+P.hop := Nat.succ_mul _ _
theorem depth_le (hj : j ≤ P.last+1) : P.depth j ≤ P.R := Nat.mul_le_mul_right _ hj
theorem cutoff_next (j : ℕ) : P.cutoff (j+1) = P.cutoff j-P.hop := by
  unfold cutoff; rw [depth_next]; omega

theorem length_le (hj : j ≤ P.last+1) : 8*P.space j ≤ P.m := by
  have := P.depth_le hj
  unfold space m
  omega

theorem m_large : 8 ≤ P.m := by unfold m; omega

theorem moving (hj : j ≤ P.last+1) : P.space j + P.cutoff j ≤ 10*P.last+22 := by
  unfold space cutoff; omega

theorem total_le (hj : j ≤ P.last+1) :
    P.total j+P.T+8*(P.hop:ℤ) ≤ 3*P.cutoff j := by
  have := P.strong
  have := P.room
  have := P.tax_limit (j := j) (by omega)
  have := P.depth_le hj
  have := P.hop_large
  unfold total linear error cutoff
  omega

end Plan

end Schedule
end Kitaev
