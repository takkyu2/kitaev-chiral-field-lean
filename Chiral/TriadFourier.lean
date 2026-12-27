module

public import Chiral.TriadPauli
public import Chiral.TriadWeight

/-!
# Fourier formula for the oriented sum and convex combinations of the three vacua
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Grid Bloch Effective
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y m σ : ℝ} {U R : Obs L} {w : Fin 3 → ℂ}
    {t : Fin 3 → Bool → ℂ}

theorem wave_amp (hL : 2 ≤ L) (u : Bool → ℂ) (k : Cell L) (a : Axis) :
    waveBasis L u (offset L a) k = amp u k a / (L:ℂ) := by
  have h : (1 : ZMod L).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < L from hL)
  fin_cases a <;> simp [waveBasis,amp,atZero,wave,offset,h]

theorem cyclic_sum (hL : 2 ≤ L) (x y m : ℝ) (u : Bool → ℂ) :
    (∑ a : Axis, ∑ k : Cell L, waveBasis L u (offset L (a+1)) k *
      samples L u (occupied x y m) k 1 1 * star (waveBasis L u (offset L a) k)) =
    moment x y m L u := by
  rw [Finset.sum_comm,moment,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [cycle,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [wave_amp hL,wave_amp hL,star_div₀,star_natCast]
  ring

theorem convex_bound (hL : 3 ≤ L) (hx : Near x) (hy : Near y) (hs : 0 < m*σ)
    (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) (ht : ∀ i b, ‖t i b‖ = 1) :
    3*(m*σ)/(4+6*|m|) ≤ σ*(2*(∑ i, w i * moment x y m L (t i)).im) := by
  have h₀ : ∑ i, (w i).re = 1 := by rw [← Complex.re_sum,hw,Complex.one_re]
  have hwi (i : Fin 3) : (w i).im = 0 := (Complex.nonneg_iff.mp (hn i)).2.symm
  rw [Complex.im_sum]
  calc
    _ = ∑ i, (w i).re * (3*(m*σ)/(4+6*|m|)) := by rw [← Finset.sum_mul,h₀,one_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.mul_im,hwi,zero_mul,add_zero,moment_im hL]
      have h := response_lower hL hx hy (left_ne_zero_of_mul hs.ne') (ht i)
      have hp := (Complex.nonneg_iff.mp (hn i)).1
      convert mul_le_mul_of_nonneg_left h (mul_nonneg hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        hs.le)) using 1 <;> ring

end Triad
end Kitaev
