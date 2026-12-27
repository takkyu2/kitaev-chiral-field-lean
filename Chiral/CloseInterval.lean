module

public import Chiral.Stitch
public import Chiral.Under

/-!
# Turning a norm-small final discrepancy into exact compression
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

open scoped Kronecker
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {g k : Gauge L}
variable {s r n m j l w : ℕ} {x y κ t u a b c ε : ℝ}
variable {X Y P R T : Obs L} {G B E : Op (Pin L)}

open Scale

omit [NeZero L] in
theorem last_radius (hr : 1 ≤ r) (hL : 2*r < L/2) (hl : Even L) :
    ∃ j : ℕ, legRadius r j < L/2 ∧ (L:ℝ) ≤ (8*4^j)*(2*r:ℝ) := by
  let j := Nat.log 4 ((L/2-1)/(2*r))
  have hj : 4^j ≤ (L/2-1)/(2*r) := Nat.pow_log_le_self 4
    (Nat.div_pos (by omega) (by omega) : 0 < (L/2-1)/(2*r)).ne'
  have hk : (L/2-1)/(2*r) < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  have hh := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mp hj
  have ht := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*r)).mp hk
  rw [pow_succ] at ht
  refine ⟨j,?_,?_⟩
  · unfold legRadius; rw [← mul_assoc,mul_comm (2*r)]; omega
  exact_mod_cast (show L ≤ 8*4^j*(2*r) by
    rw [show 8*4^j*(2*r)=2*(2*r*(4^j*4)) by ring]
    obtain ⟨a,ha⟩ := hl
    rw [mul_comm (2*r)]
    omega)

def Matches (U X Y : Obs L) (z : ℂ) := U * (Y + z • (1:Obs L) - X) * U = 0

def closeAt (U X Y : Obs L) (z : ℂ) := Y - U * (Y + z • (1:Obs L) - X) * U

theorem close_matches {U : Obs L} (hu : IsStarProjection U) (X Y : Obs L) (z : ℂ) :
    Matches U X (closeAt U X Y z) z := by
  rw [Matches,closeAt,sub_add_eq_add_sub,sub_right_comm,
    mul_sub,sub_mul,← mul_assoc U (U * _),← mul_assoc U U,hu.isIdempotentElem.eq,
    mul_assoc _ U U,hu.isIdempotentElem.eq,sub_self]

theorem close_herm {U : Obs L} {z : ℂ} (hu : IsStarProjection U) (hx : star X = X)
    (hy : star Y = Y) (hz : star z = z) : star (closeAt U X Y z) = closeAt U X Y z := by
  rw [closeAt,star_sub,hy,star_mul,star_mul,hu.isSelfAdjoint.star_eq,star_sub,hx,star_add,hy,
    star_smul,hz,star_one,mul_assoc]

def sumCost (n : ℕ) := 4+8*(4:ℝ)^n+4*(8:ℝ)^n

theorem close_envelope {U : Obs L} {z : ℂ} (ha : 0 ≤ a)
    (hL : (L:ℝ) ≤ (8*4^j)*(2*r:ℝ))
    (hy : Envelope p n Y (stitchCost a n j) (2*r))
    (ht : ‖U * (Y + z • (1:Obs L) - X) * U‖ ≤ 2*a*fade n j) :
    Envelope p n (closeAt U X Y z) (sumCost n*a) (2*r) := by
  have hh : ‖U * (Y + z • (1:Obs L) - X) * U‖ * ((8:ℝ)*4^j)^n ≤ 2*8^n*a := by
    apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    rw [mul_pow,fade]
    calc
      _ = 2*8^n*a * ((1:ℝ)/2)^j := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hv : (1:ℝ) ≤ 8*4^j := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  apply (hy.sub (Envelope.volume p (by positivity) hv hL hh)).mono (by positivity) _ le_rfl
  unfold sumCost
  linarith only [stitch_limit ha n j]

end Soft
end Kitaev
