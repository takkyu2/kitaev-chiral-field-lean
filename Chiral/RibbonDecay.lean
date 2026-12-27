module

public import Chiral.RibbonBasis

/-!
# Uniform polynomial bounds for strip errors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder


variable {f g : ℕ → ℝ} {t : ℝ}

/-- One choice of approximants works to every polynomial order. -/
def Decays (f : ℕ → ℝ) := ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n*((n:ℝ)+1)^k ≤ C

theorem Decays.add (h : Decays f) (h' : Decays g) : Decays fun n => f n + g n := by
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  obtain ⟨D,hD,hd⟩ := h' k
  exact ⟨_,add_nonneg hC hD,fun n => by rw [add_mul]; exact add_le_add (hc n) (hd n)⟩

theorem Decays.scale (h : Decays f) (ht : 0 ≤ t) : Decays fun n => t*f n := by
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  exact ⟨_,mul_nonneg ht hC,fun n => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc n) ht⟩

theorem Decays.pow (h : Decays f) (p : ℕ) : Decays fun n => ((n:ℝ)+1)^p*f n := by
  intro k
  obtain ⟨C,hC,hc⟩ := h (p+k)
  exact ⟨C,hC,fun n => by dsimp; rw [mul_comm _ (f n),mul_assoc,← pow_add]; exact hc n⟩

theorem Decays.sqrt (h : Decays f) : Decays fun n => Real.sqrt (f n) := by
  intro k
  obtain ⟨C,hC,hc⟩ := h (k*2)
  refine ⟨_,Real.sqrt_nonneg C,fun n => ?_⟩
  rw [← Real.sqrt_sq (show 0 ≤ ((n:ℝ)+1)^k by positivity),← Real.sqrt_mul'
    _ (sq_nonneg _),← pow_mul]
  exact Real.sqrt_le_sqrt (hc _)

theorem decays_exp (ht : 0 < t) : Decays fun n => Real.exp (-(t*n)) := by
  intro k
  have h := Real.summable_pow_mul_exp_neg_nat_mul k ht
  have hi := h.mul_left (Real.exp t)
  have hn (n : ℕ) : 0 ≤ Real.exp t * ((n:ℝ)^k * Real.exp (-t*n)) := by positivity
  refine ⟨∑' n : ℕ, Real.exp t * ((n:ℝ)^k * Real.exp (-t*n)),tsum_nonneg hn,fun n => ?_⟩
  apply le_trans _ (hi.le_tsum (n+1) (fun j _ => hn j))
  rw [Nat.cast_add,Nat.cast_one,mul_left_comm (Real.exp t),← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem Decays.mono (h : Decays f) (he : ∀ n, g n ≤ f n) : Decays g := by
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  exact ⟨C,hC,fun n => (mul_le_mul_of_nonneg_right (he _) (by positivity)).trans (hc n)⟩

end Ribbon
end Kitaev
