module

public import Chiral.Room

/-!
# A pure relative form bound with respect to the actual finite-volume ground energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ t C a e v : ℝ} {r m n d N : ℕ}
variable {T : Cell L → Obs L}

theorem coeff_le (ha : 0 ≤ a) (ht : 0 < t) (hb : t ≤ barrier) (r : ℕ) :
    a ≤ coeff a r t := by
  have hh : 1 ≤ 128*((r:ℝ)+1)^2/t := by
    rw [le_div_iff₀ ht,one_mul]
    exact hb.trans (by unfold barrier; nlinarith [Nat.cast_nonneg (α := ℝ) r])
  rw [coeff,mul_assoc]
  exact le_mul_of_one_le_right ha (one_le_mul_of_one_le_of_one_le hh (by norm_num))

theorem Setup.fit_error (h : Setup r n m d C t e v) (hr : Room L r x y κ e t)
    (ha : 0 ≤ a) (hh : E (exactH L x y κ) 1 - origin L x y κ ≤ e/2) :
    shellRemainder L r a + coeff a r t * (E (exactH L x y κ) 1 - origin L x y κ)
      ≤ coeff a r t * (2*e) := by
  have hb := coeff_le ha h.frequency h.ceiling r
  have hc := ha.trans hb
  have hp := h.energy
  rw [show shellRemainder L r a = a*(2*(512*r:ℝ)^3/L) by unfold shellRemainder; ring]
  apply (add_le_add (mul_le_mul_of_nonneg_left hr.2.2.2.2 ha)
    (mul_le_mul_of_nonneg_left hh hc)).trans
  linarith only [mul_le_mul_of_nonneg_right hb hp.le,mul_nonneg hc hp.le]

theorem Setup.exact_relative (h : Setup r n m d C t e v) (hr : Room L r x y κ e t)
    (hl : Even L) (hx : Near x) (hy : Near y) (hk : κ ≠ 0) (hκ : |κ| ≤ Patch.maxMass 80)
    (ha : 0 ≤ a) (hh : ∀ p, (T p).IsHermitian) (ho : ∀ p, LocalSix p (T p) a v)
    (hs : ∀ p, ‖T p‖ ≤ a)
    (he : ∀ p, Kills (exactH L x y κ) (E (exactH L x y κ) 1+2*e) (T p)) :
    Bounds (∑ p, T p) ((2*coeff a r t) • aboveFirst (exactH L x y κ)) := by
  obtain ⟨hu,hb⟩ := hr.spectrum hl hx hy hk hκ h.energy
  have h₂ := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hr.1
  have hv := h.relative_bound hr.1 hl hx hy hk hκ hr.2.1 ha hh ho hs (fun i => (he i).mono hu)
  have ht : (∑ p, T p).IsHermitian := by
    change star (∑ p, T p) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hh i).star_eq
  apply remove_tail (spinH_hermitian h₂ _ _ _ _) ht (ha.trans (coeff_le ha h.frequency h.ceiling _))
    _ (h.fit_error hr ha hb) hv
  intro z u he' hz
  rw [Matrix.sum_mulVec]
  exact Finset.sum_eq_zero (fun i _ => he i z u he' hz)

end Shell
end Kitaev
