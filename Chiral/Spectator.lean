module

public import Chiral.RealWaves

/-!
# An even representation using a single orthogonal spectator mode
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana
open scoped MatrixOrder
variable {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
variable {U : n → Op d} {f k : n → ℝ} {A B C V W P : Op d}

def attach (C V : Op d) := Complex.I • (star C * V)

omit [DecidableEq d] in
theorem attach_star (hv : star C * V + star V * C = 0) : star (attach C V) = attach C V := by
  rw [attach,star_smul,Complex.star_def,Complex.conj_I,star_mul,star_star,
    eq_neg_of_add_eq_zero_right hv,neg_smul,smul_neg,neg_neg]

theorem attach_product (hc : C ∈ unitary (Op d)) (V W : Op d) :
    star (attach C V) * attach C W = star V * W := by
  simp only [attach,star_smul,Complex.star_def,Complex.conj_I,star_mul,star_star,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  rw [← mul_assoc,mul_assoc (star V),hc.2,mul_one]

theorem attach_mul (hc : C ∈ unitary (Op d)) (hv : star (attach C V) = attach C V) (W : Op d) :
    attach C V * attach C W = star V * W := by
  rw [← hv,attach_product hc]

theorem attach_pair (h : Legs U) (hc : C ∈ unitary (Op d))
    (hf : star (attach C (waveSum U f)) = attach C (waveSum U f))
    (hk : star (attach C (waveSum U k)) = attach C (waveSum U k)) :
    Pair (attach C (waveSum U f)) (attach C (waveSum U k)) := by
  constructor
  · intro B
    rw [attach_mul hc hf,attach_mul hc hk,waves_car h]
    exact (Commute.one_left _).smul_left _
  intro B
  rw [attach_mul hc hk,wave_product h]
  exact (Commute.one_left _).smul_left _

omit [DecidableEq d] in
theorem attach_comm (hp : P.IsHermitian) (hc : Commute C P) (hv : Commute V P) :
    Commute (attach C V) P := by
  have he : Commute (star C) P := by
    have he := congrArg star hc.eq
    rw [star_mul,star_mul,show star P = P from hp] at he
    exact he.symm
  exact (he.mul_left hv).smul_left _

theorem spoke_herm (h : Legs U) {i : n} (hi : f i = 0) :
    star (attach (waveSum U f) (U i)) = attach (waveSum U f) (U i) :=
  attach_star (by rw [wave_car h,hi,Complex.ofReal_zero,mul_zero,zero_smul])

theorem spoke_reflect (h : Legs U) (hf : ∑ i, (f i)^2 = 1) {i : n} (hi : f i = 0) :
    Reflection (attach (waveSum U f) (U i)) :=
  ⟨spoke_herm h hi,(attach_mul (wave_unit h hf) (spoke_herm h hi) _).trans (h.unit i).1⟩

theorem attach_real (h : Legs U) (ho : ∀ i, f i * k i = 0) :
    star (attach (waveSum U f) (waveSum U k)) = attach (waveSum U f) (waveSum U k) := by
  apply attach_star
  have he (i) : (k i:ℂ) * (f i:ℂ) = 0 := by
    rw [mul_comm,← Complex.ofReal_mul,ho,Complex.ofReal_zero]
  simp only [waves_car h,he,Finset.sum_const_zero,mul_zero,zero_smul]

theorem attach_car (h : Legs U) (hc : C ∈ unitary (Op d)) {i : n}
    (hx : star (attach C (waveSum U k)) = attach C (waveSum U k))
    (hi : star (attach C (U i)) = attach C (U i)) :
    attach C (waveSum U k) * attach C (U i) + attach C (U i) * attach C (waveSum U k) =
      (2*(k i:ℂ)) • (1:Op d) := by
  rw [attach_mul hc hx,attach_mul hc hi,wave_car h]

omit [DecidableEq d] in
theorem attach_intertwine (h : star A = A) (hb : star B = B) (hc : C * A = B * C)
    (hv : V * A = B * V) : Commute (attach C V) A := by
  have he := congrArg star hc
  rw [star_mul,star_mul,h,hb] at he
  change _ * _ = _ * _
  rw [attach,Matrix.smul_mul,Matrix.mul_smul,mul_assoc,hv,← mul_assoc,← he,mul_assoc]

end Wick
end Kitaev
