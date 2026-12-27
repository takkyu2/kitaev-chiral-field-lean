module

public import Chiral.EvenSpin

/-!
# Closure of the soft-column comparison, including the odd parity and the empty-disk cases
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

set_option synthInstance.maxSize 1024

variable {L : ℕ} [NeZero L] {p : Cell L} {g k : Gauge L}
variable {r s n j l m w : ℕ} {x y κ t C a b : ℝ} {X Y P Z : Obs L}
variable {B F D : Op (Pin L)}

variable {u e q z : ℝ} {V : Obs L} {R J : Op (Duplex (Space L))}

theorem Cancels.ground (h : Cancels k x y κ e V) (he : 0 < e) (hp : Slice k x y κ P) :
    V * P = 0 := Kills.mul h (le_add_of_nonneg_right he.le) hp.action

theorem narrow_control (h₂ : 2 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hk : κ ≠ 0) (hu : 0 < u) (hv : u ≤ 1) (hL : 8 ≤ L*bulkGap x y κ)
    (hp : Slice k x y κ P) (hn : P ≠ 0) (hY : IsStarProjection Y)
    (hZ : sector k * Y = Y) (hs : s < L/2) (ho : Local (p,false) s X)
    (hV : Cancels k x y κ e V) (he : 0 < e) (hz : 0 ≤ z)
    (hi : bulkGap x y κ < 8*u → interference L s ≤ z) (l n : ℕ) :
    ‖observe k p (X*X) * narrow k x y κ u p l Y P‖ ≤
      ‖X‖ * (2*‖X-V‖ + ‖V‖*momentError n (bandwidth l u) e) + z*‖X‖^2 := by
  have hf : nflux k = 0 := (Classical.byContradiction
    (fun h => hn (hp.active h)) : nflux k = 0 ∧ ¬periodic k).1
  by_cases hn' : soft (high k x y κ u) = 0
  · apply (narrow_unmixed hl hx hy hk hn' hp hn hY hZ p l X).trans
    have hh := contract_right (proj_norm hp.proj) (X-V)
    rw [sub_mul,hV.ground he hp,sub_zero] at hh
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_add_of_le_of_nonneg (hh.trans (by linarith [norm_nonneg (X-V)]))
    exact mul_nonneg (norm_nonneg _) (momentError_nn _ (bandwidth_pos _ hu).le he.le)
  have hgap : bulkGap x y κ < 8*u := lt_of_not_ge (fun ht => hn' (no_soft hl hf hx hy hk hu ht))
  have huL : 1 ≤ L*u := by
    linarith only [hL,mul_le_mul_of_nonneg_left hgap.le (Nat.cast_nonneg L)]
  obtain ⟨J,hj⟩ := soft_flip h₂ hl hf hx hy hk hu hn' hs ho l
  have hb : ‖narrow k x y κ u p l Y P‖ ≤ 1 :=
    (narrow_energy h₂ hl hx hy hk hu hv huL hp hn hY p l 0).first
  exact (parity_spin h₂ hV he hb (narrow_energy h₂ hl hx hy hk hu hv huL hp hn hY p l n) hj).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi hgap) (sq_nonneg _)))

end Shell
end Kitaev
