module

public import Chiral.BallCover

/-!
# A polynomial weight measuring distance from an arbitrary initial ball
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

def weightAt (p : Cell L) (B s n : ℕ) (q : Cell L) :=
  (((B+(rad p q - s) : ℕ) : ℝ)) ^ n

omit [NeZero L] in
theorem weightAt_nn (p : Cell L) (B s n : ℕ) (q : Cell L) :
    0 ≤ weightAt p B s n q := by unfold weightAt; positivity

theorem weightAt_step (p : Cell L) (s n : ℕ) (h : rad o q ≤ k*B) :
    weightAt p B s n o ≤ ((k:ℝ)+1)^n * weightAt p B s n q := by
  have hh := rad_triangle p q o
  rw [rad_symm q o] at hh
  have hv : B+(rad p o - s) ≤ (k+1)*(B+(rad p q - s)) := by
    rw [add_mul,one_mul,mul_add]
    omega
  unfold weightAt
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast hv

theorem weightAt_meet {Z : Cell L} (p : Cell L) (s n : ℕ) (ho : rad o q ≤ (k+1)*B) (hz : Z ∈ net q B k) :
    weightAt p B s n o ≤ (2*((k:ℝ)+1))^n * weightAt p B s n Z := by
  have he := net_close hz
  have hh : rad o Z ≤ (2*k+1)*B := by
    have := rad_triangle o q Z
    rw [add_mul,one_mul] at ho
    rw [add_mul,mul_assoc]
    omega
  have hv := weightAt_step p s n hh
  rw [show (↑(2*k+1):ℝ)+1 = 2*((k:ℝ)+1) by push_cast; ring] at hv
  exact hv

theorem covered_area (p : Cell L) (hB : 0 < B) (k : ℕ) :
    ((Propagation.cells p ((k+1)*B)).card:ℝ) ≤ 16*((k:ℝ)+1)^2*B^2 := by
  have hh : (k+1)*B+1 ≤ 2*((k+1)*B) := by
    have : 0 < (k+1)*B := by positivity
    omega
  apply le_trans (b := (↑(4*((k+1)*B+1)^2 : ℕ):ℝ)) (Nat.cast_le.mpr (cells_card _ _))
  apply le_trans (b := (↑(4*(2*((k+1)*B))^2 : ℕ):ℝ))
  · exact Nat.cast_le.mpr (by gcongr)
  push_cast
  exact le_of_eq (by ring)

end Scale
end Kitaev
