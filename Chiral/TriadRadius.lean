module

public import Chiral.TriadWindow

/-!
# One fixed support radius for all volumes and all band states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Triad
open Continuation
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {U R : Obs L} {d : ℕ → ℝ} {σ b : ℝ}

theorem radius (hb : 0 < b) (σ : ℝ) (d : ℕ → ℝ) :
    ∃ k : ℕ, ∀ r : ℕ, k ≤ r → |σ| * (96*d 1 / ((r:ℝ)+1)^1) ≤ b/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|σ| * (96*d 1)/(b/2))
  refine ⟨k,fun r hr => ?_⟩
  have h : (k:ℝ) ≤ r := by exact_mod_cast hr
  rw [pow_one,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (b/2)]
  exact (div_le_iff₀ (by positivity : 0 < b/2)).mp (by linarith only [hk,h])

theorem retains (hd : ∀ n, 0 ≤ d n) (hl : LocalMap U d) (hr : State R)
    (h : b ≤ σ*(mean R (dress U (operator L))).re)
    {r : ℕ} (hc : |σ| * (96*d 1 / ((r:ℝ)+1)^1) ≤ b/2) :
    b/2 ≤ σ*(mean R (probe U r)).re := by
  have he := (mul_le_mul_of_nonneg_left (read_error hd hl hr 1 r) (abs_nonneg σ)).trans hc
  rw [← abs_mul,mul_sub,abs_le] at he
  linarith only [he.2,h]

end Triad
end Kitaev
