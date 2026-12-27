module

public import Chiral.ClosePlan

/-!
# Estimate of the many-body gap relative to the bulk mass
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft Paths Majorana FluxBound Matter Bloch
open scoped MatrixOrder

variable {N n l j k : ℕ} {a b c x y κ : ℝ} {P : Plan}
variable {L : ℕ} [NeZero L] {p : Cell L} {A H D : Obs L} {V X Y : Cell L → Obs L}
variable {d : Chart (exactH L x y κ)}

open Thermal FinalStep Filter
variable {g v u w : ℝ} {F : Frame (Space L)}

namespace Plan
variable (P)

theorem compare_bulk (h : Base N) (hn : 32*((P.last:ℝ)+2) ≤ N)
    (hz : 16*P.g N ≤ u) (hw : Clear H (P.g N))
    (ht : |spacing H-u| ≤ P.c N)
    (hh : |spacing A-spacing H| ≤ 2*(P.price N P.last+P.b N)*extent H+4*P.c N) :
    |spacing A-u| ≤ P.accuracy N*u := by
  have hg := P.gpos h
  have hb := P.bpos h
  obtain ⟨ha,_,hc⟩ := P.final_fees h hn
  have he : extent H ≤ 2*u := by
    have hp := hw.width
    have hs := (abs_le.mp ht).2
    unfold FinalStep.extent
    unfold spacing at hs
    linarith
  have hu := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg ha hb.le))
  have hv : P.c N ≤ P.b N*u := mul_le_mul_of_nonneg_left (by linarith : P.g N ≤ u) hb.le
  have hi := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.last) (mul_nonneg hb.le (by linarith : 0 ≤ u))
  have hy : P.price N P.last = ((P.last:ℝ)+1)*P.b N := rfl
  apply (abs_sub_le _ (spacing H) _).trans
  apply (add_le_add hh ht).trans
  rw [hy] at hu ⊢
  unfold accuracy
  linarith only [hu,hv,hi,mul_nonneg hb.le (by linarith : 0 ≤ u)]

/-- A two-sided spectral estimate. The only reference to the input operator
is its Hermiticity and the initial local normal form, with no path gap. -/
theorem estimate :
    ∃ l : ℕ, ∀ᶠ N : ℕ in atTop, P.accuracy N ≤ 1/4 ∧
    ∀ x y κ, NearModel x y κ → 16*P.g N ≤ bulkGap x y κ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], Even L → ∀ A : Obs L, A.IsHermitian →
      Prepared P N l x y κ A → |spacing A-bulkGap x y κ| ≤ P.accuracy N*bulkGap x y κ := by
  obtain ⟨l,_,hr⟩ := P.run (n := P.orderOut) (by unfold orderOut; omega)
  refine ⟨l,?_⟩
  filter_upwards [large_base,large_nat (32*((P.last:ℝ)+2)),hr,P.final_accepts,
    allowances_large P.orderOut P.m] with N h hn hi hu hc
  refine ⟨P.accuracy_small h hn,?_⟩
  intro x y κ hm hg
  have hh := hm.control (P.gpos h) hg (P.size_pos h).le (P.cpos h) (P.vone h)
    (P.final_v h) (P.final_loss h)
  have hb := hm.levels (P.cpos h) (by
    linarith only [hg,(P.final_fees h hn).2.2,P.gpos h])
  filter_upwards [hi _ _ _ hm,hu _ _ _ hm,hh,hb] with L he hv hw ht
  intro inst hl A ha hd
  obtain ⟨F,hF⟩ := hw hl (hv hl)
  exact P.compare_bulk h hn hg hF.clear (ht hl).2 (P.compare_last h hn hc hF ha (he hl A hd))

end Plan

end Schedule
end Kitaev
