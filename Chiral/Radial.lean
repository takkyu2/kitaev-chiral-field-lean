module

public import Chiral.RootBarrier

/-!
# Normalized vacuum moments of all degrees on the periodic honeycomb
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Real Set


def energyFrac (i : Cell L) : ℝ := ‖1 + root i.1 + root i.2‖ / 3
def radial (L : ℕ) [NeZero L] (n : ℕ) := meanCell (fun i : Cell L => energyFrac i ^ n)
def oddMean (L : ℕ) [NeZero L] (k : ℕ) := radial L (2*k+1)

theorem frac_sq (i : Cell L) : energyFrac i ^ 2 = bandSq i / 9 := by
  rw [energyFrac,_root_.div_pow,bandSq]; norm_num

theorem frac_mem (i : Cell L) : energyFrac i ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold energyFrac; positivity,?_⟩
  rw [energyFrac,div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  have he := (norm_add_le (1 + root i.1) (root i.2)).trans
    (add_le_add_left (norm_add_le (1:ℂ) (root i.1)) _)
  norm_num at he ⊢
  exact he

theorem band_mem (i : Cell L) : bandSq i ∈ Icc (0:ℝ) 9 := by
  have hh := pow_le_one₀ (frac_mem i).1 (frac_mem i).2 (n := 2)
  rw [frac_sq] at hh
  exact ⟨sq_nonneg _,by linarith⟩

theorem complement_mem (i : Cell L) : 1 - bandSq i / 9 ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [(band_mem i).1,(band_mem i).2]

theorem frac_root (i : Cell L) : √(1-(1-bandSq i / 9)) = energyFrac i := by
  rw [sub_sub_cancel,← frac_sq,sqrt_sq (frac_mem i).1]

theorem radial_even {n : ℕ} (hn : n < L) :
    radial L (2*n) = moment n / (9:ℝ)^n := by
  have h (i : Cell L) : energyFrac i^(2*n) = ((9:ℝ)^n)⁻¹ * bandSq i ^ n := by
    rw [pow_mul,frac_sq,_root_.div_pow,div_eq_inv_mul]
  unfold radial
  simp_rw [h]
  rw [mean_scale,moment_eq hn,div_eq_inv_mul]

theorem radial_odd (L : ℕ) [NeZero L] (n : ℕ) :
    oddMean L n = meanCell (fun i : Cell L => (bandSq i / 9)^n * energyFrac i) := by
  simp only [oddMean,radial,pow_succ _ (2*n),pow_mul,frac_sq]

theorem odd_box (L : ℕ) [NeZero L] (n : ℕ) : oddMean L n ∈ Icc (0:ℝ) 1 := by
  refine ⟨mean_nn fun i => pow_nonneg (frac_mem i).1 _,?_⟩
  exact (mean_mono fun i => pow_le_one₀ (frac_mem i).1 (frac_mem i).2).trans_eq (mean_const 1)

theorem walks_zero (L : ℕ) [NeZero L] : walks L 0 = 1 := by simp [walks,mean_const]

theorem walks_one (h : 1 < L) : walks L 1 = 6 := by
  have he := moment_eq h
  simp only [pow_one,show moment 1 = 3 by decide +kernel,Nat.cast_ofNat] at he
  simp only [walks,pow_one,mean_sub,mean_const,he]
  norm_num

theorem mean_abs_le {f : Cell L → ℝ} {δ : ℝ} (h : ∀ i, |f i| ≤ δ) :
    |meanCell f| ≤ δ := by
  exact abs_le.mpr ⟨(mean_const (-δ)).symm.trans_le
    (mean_mono fun i => (abs_le.mp (h i)).1),
    (mean_mono fun i => (abs_le.mp (h i)).2).trans_eq (mean_const δ)⟩

theorem mean_error {f g : Cell L → ℝ} {δ : ℝ} (h : ∀ i, |f i - g i| ≤ δ) :
    |meanCell f - meanCell g| ≤ δ := by
  rw [← mean_sub]
  exact mean_abs_le h

end Defect
end Kitaev
