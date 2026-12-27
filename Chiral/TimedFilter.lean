module

public import Chiral.TimedTransfer

/-!
# The two exact frequency filters preserve a spatial moment at scale g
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

variable {T S : Obs L → Obs L} {d e g z : ℝ}

open Real
variable {F : Frame (Space L)}

def fee (n j : ℕ) := moment j + moment (4*n+j) * (2*π)^(4*n)

theorem fee_large (n j : ℕ) : moment j ≤ fee n j :=
  le_add_of_nonneg_right (mul_nonneg (moment_nn _) (by positivity))

theorem fee_nn (n j : ℕ) : 0 ≤ fee n j := (moment_nn _).trans (fee_large n j)

theorem fee_eq (hg : 0 < g) (a : ℝ) (n j : ℕ) :
    moment j * a + moment (4*n+j) * (a * g^(4*n)) * timeScale g^(4*n) = fee n j * a := by
  rw [timeScale,div_pow,fee]
  field_simp

theorem weight_eq (a b v : ℝ) (n r : ℕ) :
    b * weight n r v a * ((r:ℝ)+1)^n = b*a*v^n := by
  rw [weight,← mul_div_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc]

theorem Travels.channel (h : Travels A n g v c) (ha : A.IsHermitian) (hf : Diagonalizes A F)
    (hx : Envelope p n X a v) (hv : 0 ≤ v) (hc : 1 ≤ c) (hg : 0 < g) :
    Envelope p n (Frequency.channel A F g X) (fee n 0*(c*a)) v := by
  have hb := hx.nn
  have hd := zero_le_one.trans hc
  refine ⟨(channel_le ha hf hg X).trans (mul_le_mul (fee_large _ _)
    (hx.norm.trans (le_mul_of_one_le_left hb hc)) (norm_nonneg _) (fee_nn _ _)),fun r => ?_⟩
  have ht := channel_map ha hf hg X (loss (p,false) r) (h.tail hx hv hd hg.le r)
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
    ((congrArg (fun z => z * ((r:ℝ)+1)^n) (fee_eq hg _ n 0)).trans (weight_eq _ _ _ _ _))

theorem Travels.generator (h : Travels A n g v c) (ha : A.IsHermitian) (hf : Diagonalizes A F)
    (hx : Envelope p n X a v) (hv : 0 ≤ v) (hc : 1 ≤ c) (hg : 0 < g) :
    Envelope p n (Frequency.generator A F g X) (2*π*fee n 1*(c*a)/g) v := by
  have hb := hx.nn
  have hd := zero_le_one.trans hc
  refine ⟨(generator_le ha hf hg X).trans ?_,fun r => ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (fee_large _ _) (by positivity))
      (hx.norm.trans (le_mul_of_one_le_left hb hc)) (norm_nonneg _)
      (mul_nonneg (by positivity) (fee_nn _ _))) hg.le
  have hw := weight_nn hv (mul_nonneg hd hb) n r
  have ht := generator_map ha hf hg X (loss (p,false) r) (by positivity :
    0 ≤ weight n r v (c*a)*g^(4*n)) (h.tail hx hv hd hg.le r)
  rw [fee_eq hg] at ht
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
  rw [mul_right_comm,weight_eq,timeScale]
  ring

end Scale
end Kitaev
