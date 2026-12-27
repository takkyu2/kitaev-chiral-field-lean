module

public import Chiral.ProbeBound
public import Chiral.ProbeBracket

/-!
# Area cost for the visible part of an interaction layer
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Scale
open Paths Propagation Pauli Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {p q o : Cell L} {s r m n j B k : ℕ}
variable {X Y Z A C : Obs L} {u v w a b c t : ℝ}

theorem Watches.single (h : Watches p B s n X a) (hB : 0 < B)
    (ho : rad o q ≤ (k+1)*B) (hl : Local (q,false) (k*B) Y) :
    weightAt p B s n o * ‖visible o B Y X‖ ≤ 32*factor k n*‖Y‖*a := by
  have ha := h.nn
  apply (mul_le_mul_of_nonneg_left (visible_cost o B Y X) (weightAt_nn _ _ _ _ _)).trans
  have he := h.approach hB ho hl
  have hv : 1 * (‖Y‖*a) ≤ factor k n * (‖Y‖*a) :=
    mul_le_mul_of_nonneg_right (one_factor _ _) (by positivity)
  linarith only [he,hv,mul_le_mul_of_nonneg_left (h o) (norm_nonneg Y),
    show 0 ≤ ‖Y‖*a by positivity]

theorem visible_layer (o : Cell L) (X : Obs L) (G : Cell L → Obs L)
    (hl : ∀ q, Local (q,false) (k*B) (G q)) :
    visible o B (∑ q, G q) X =
      ∑ q ∈ Propagation.cells o ((k+1)*B), visible o B (G q) X := by
  rw [visible_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  rw [cells_mem,add_mul,one_mul,rad_symm] at hq
  exact visible_zero (hl _) (lt_of_not_ge hq) _

def layerPrice (n k : ℕ) := 512 * (2:ℝ)^n * ((k:ℝ)+1)^(n+4)

theorem Watches.layer (h : Watches p B s n X a) (hB : 0 < B) (o : Cell L)
    (G : Cell L → Obs L) (hl : ∀ q, Piece (q,false) (k*B) (G q) b) :
    weightAt p B s n o * ‖visible o B (∑ q, G q) X‖ ≤ layerPrice n k * B^2 * b * a := by
  have ha := h.nn
  have hb := (hl o).nonneg
  have hf := (show (0:ℝ) ≤ 1 by norm_num).trans (one_factor k n)
  rw [visible_layer o X G (fun q => (hl q).loc)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weightAt_nn _ _ _ _ _)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_card_nsmul _ _ (32 * factor k n * b * a) fun q hq =>
    (h.single hB (cells_mem.mp hq) (hl q).loc).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl q).size (by positivity)) ha)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (covered_area o hB _) (by positivity)).trans_eq
  unfold factor layerPrice
  rw [mul_pow,pow_add]
  ring

end Scale
end Kitaev
