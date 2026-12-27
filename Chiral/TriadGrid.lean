module

public import Chiral.Grid

/-!
# Parseval identity on arbitrary distinct cell displacements
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Grid
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι]

def trig (v : ι → Cell L) (c : ι → ℂ) (k : Cell L) :=
  ∑ i, c i * wave (v i) k

theorem trig_zero {v : ι → Cell L} (hv : ∀ i, v i ≠ 0) (c : ι → ℂ) :
    ∑ k, trig v c k = 0 := by
  unfold trig
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,wave_orth,ite_eq_right (hv _),mul_zero,Finset.sum_const_zero]

theorem orthogonal_term {v w : Cell L} (a b : ℂ) :
    ∑ k, a * wave v k * star (b * wave w k) =
      if v = w then (L:ℂ)^2 * (a * star b) else 0 := by
  have he (k : Cell L) : a * wave v k * star (b * wave w k) =
      a * star b * wave (v-w) k := by
    rw [sub_eq_add_neg,wave_add,← wave_star,star_mul]
    ring
  simp only [he,← Finset.mul_sum,wave_orth,sub_eq_zero]
  split <;> simp [mul_comm]

theorem trig_norm {v : ι → Cell L} (hv : Function.Injective v)
    {c : ι → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    ∑ k, ‖trig v c k‖^2 = Fintype.card ι * (L:ℝ)^2 := by
  have hn (z : ℂ) : ↑(‖z‖^2 : ℝ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [hn,trig,star_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : ι) : c i * star (c i) = 1 := by rw [← hn,hc,one_pow,Complex.ofReal_one]
  rw [show (↑(Fintype.card ι):ℂ) * (L:ℂ)^2 = ∑ _ : ι, (L:ℂ)^2 by simp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · rw [orthogonal_term,ite_eq_left rfl,he,mul_one]
  · intro j _ hj
    rw [orthogonal_term,ite_eq_right (hv.ne hj.symm)]
  · simp

end Triad
end Kitaev
