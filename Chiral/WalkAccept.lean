module

public import Chiral.WalkScan

/-!
# Validation of the integer enclosures at the two starting indices
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

namespace Scan

def base : ℤ := 10^120
def precision : ℝ := (base:ℝ)

theorem prec_pos : 0 < precision := by norm_num [precision,base]

abbrev Box := ℤ × ℤ
def Holds (x : ℝ) (b : Box) := |precision*x - b.1| ≤ (b.2:ℝ)

def accept (k n : ℕ) (b c : Box) (s : Step) : Bool :=
  let a := |base*(2*k+1-2*n:ℤ)*s.a|
  decide (a ≤ (b.2-1)*4^n) && decide (a ≤ (c.2-1)*4^n) &&
    decide (|base*s.u-b.1*36^n| ≤ 36^n) &&
    decide (|base*(9*s.u-s.v)-c.1*9*36^n| ≤ 9*36^n)

variable {n k : ℕ} {s : Step} {b c : Box}

theorem entry {x y : ℝ} {z : ℤ} {d : ℝ} (hd : 0 < d)
    (he : |x-y| ≤ halfLoss k n)
    (ha : |base*(2*k+1-2*n:ℤ)*z| ≤ (b.2-1)*4^n)
    (hz : (z:ℝ) = 4^n * coeffHalf k n)
    (hu : |precision*(d*y) - (b.1:ℝ)*d| ≤ d) :
    Holds x b := by
  have hv : |precision*(2*k+1-2*n:ℝ)*(z:ℝ)| ≤ ((b.2:ℝ)-1)*4^n := by
    unfold precision; exact_mod_cast ha
  have hh : precision*halfLoss k n ≤ (b.2:ℝ)-1 := by
    rw [hz,show precision*(2*k+1-2*n:ℝ)*(4^n*coeffHalf k n) =
        precision*(mulHalf k n*coeffHalf k n)*4^n by unfold mulHalf; ring,
        abs_mul,abs_mul,abs_of_pos prec_pos,abs_of_pos (show (0:ℝ) < 4^n by positivity)] at hv
    exact le_of_mul_le_mul_right hv (by positivity : (0:ℝ) < 4^n)
  have hj := (mul_le_mul_of_nonneg_left he prec_pos.le).trans hh
  rw [← abs_of_pos prec_pos,← abs_mul] at hj
  have hm : |precision*y-(b.1:ℝ)| ≤ 1 := by
    apply le_of_mul_le_mul_right _ hd
    rw [one_mul,← abs_of_pos hd,← abs_mul]
    rw [abs_of_pos hd]
    convert hu using 2
    ring
  rw [Holds,abs_le]
  constructor <;> linarith only [(abs_le.mp hj).1,(abs_le.mp hj).2,
    (abs_le.mp hm).1,(abs_le.mp hm).2]

theorem accepted (h : Valid L k n s) (he : accept k n b c s = true) :
    Holds (oddMean L k) b ∧ Holds (oddMean L (k+1)) c := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨h₀,h₁⟩ := seed_error L k n
  constructor
  · apply entry (show (0:ℝ) < 36^n by positivity) h₀ he.1.1.1 h.a
    rw [← h.u,precision]
    exact_mod_cast he.1.2
  apply entry (show (0:ℝ) < 9*36^n by positivity) h₁ he.1.1.2 h.a
  rw [show 9*36^n*(seed L k n-shiftSeed L k n) = 9*(s.u:ℝ)-s.v by rw [h.u,h.v]; ring,
    ← mul_assoc (c.1:ℝ),precision]
  exact_mod_cast he.2

end Scan

end Defect
end Kitaev
