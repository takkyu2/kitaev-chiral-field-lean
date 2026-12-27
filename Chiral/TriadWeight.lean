module

public import Chiral.TriadModes
public import Chiral.Mass

/-!
# A twist-independent lower bound for the oriented three-spin expectation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Grid Bloch Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y m : ℝ} {z w : ℂ} {t : Bool → ℂ}

theorem delta_upper (hx : Near x) (hy : Near y) (m : ℝ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    delta x y m z w ≤ 4 + 6*|m| := by
  have hh : |2*m*S z w| ≤ 6*|m| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [mul_le_mul_of_nonneg_left (S_bound hz hw) (abs_nonneg m)]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hu
  rw [delta,deltaSq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [hu,abs_nonneg m,pow_le_pow_left₀ (norm_nonneg _) (f_bound hx hy hz hw) 2]

def energy (x y m : ℝ) (t : Bool → ℂ) (k : Cell L) :=
  delta x y m (t false * root k.1) (t true * root k.2)

def response (x y m : ℝ) (L : ℕ) [NeZero L] (t : Bool → ℂ) :=
  (∑ k : Cell L, (cycle t k).im^2 / energy x y m t k)/(L:ℝ)^2

theorem response_lower (hL : 3 ≤ L) (hx : Near x) (hy : Near y) (hm : m ≠ 0)
    (ht : ∀ b, ‖t b‖ = 1) : 3/2 / (4 + 6*|m|) ≤ response x y m L t := by
  have hl : 0 < (L:ℝ) := by positivity
  rw [response,le_div_iff₀ (by positivity : 0 < (L:ℝ)^2),div_mul_eq_mul_div,
    ← cycle_square hL ht,Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  have hz : ‖t false * root k.1‖ = 1 := by simp [ht]
  have hw : ‖t true * root k.2‖ = 1 := by simp [ht]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (delta_pos hx hy hm hz hw)
    (delta_upper hx hy m hz hw)

theorem occupied_B (x y m : ℝ) (z w : ℂ) :
    occupied x y m z w 1 1 = ↑((1/2:ℝ) + m*S z w/delta x y m z w) := by
  simp [occupied,symbol]
  ring

theorem term_im (x y m : ℝ) (t : Bool → ℂ) (k : Cell L) :
    (cycle t k * occupied x y m (t false * root k.1) (t true * root k.2) 1 1).im =
      (cycle t k).im / 2 + m * ((cycle t k).im ^ 2 / energy x y m t k) := by
  rw [occupied_B,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    ← cycle_im,energy]
  ring

def moment (x y m : ℝ) (L : ℕ) [NeZero L] (t : Bool → ℂ) :=
  (∑ k : Cell L, cycle t k * samples L t (occupied x y m) k 1 1) / (L:ℂ)^2

theorem moment_im (hL : 3 ≤ L) (x y m : ℝ) (t : Bool → ℂ) :
    (moment x y m L t).im = m * response x y m L t := by
  rw [moment,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.im_sum]
  simp only [samples,term_im,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    cycle_total hL,zero_div,zero_add,response,mul_div_assoc]

end Triad
end Kitaev
