module

public import Chiral.WatchLayer
public import Chiral.BlockParts
public import Chiral.SpherePower

/-!
# Uniform growth coefficient for interactions with one finite spatial moment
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

def basePrice (n : ℕ) : ℝ := 32 * 2^n * 2^(n+4) * 2^(n+6)
def rowPrice (n : ℕ) : ℝ := basePrice n * powerBill

theorem rowPrice_nn (n : ℕ) : 0 ≤ rowPrice n :=
  mul_nonneg (by unfold basePrice; positivity) powerBill_nn

theorem price_sum (n k : ℕ) (ha : 0 ≤ a) :
    layerPrice n (k+1) * price (n+6) k a ≤ basePrice n * a * invSphere k := by
  unfold layerPrice price basePrice invSphere
  have h : ((↑(k+1):ℝ)+1) ≤ 2*((k:ℝ)+1) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (n+4))
      (by positivity : (0:ℝ) ≤ 512 * 2^n)) (by positivity)).trans_eq
  rw [mul_pow,show n+6=n+4+2 by omega, pow_add ((k:ℝ)+1) (n+4)]
  field_simp
  ring

def Small (B n : ℕ) (G : Obs L) (b : ℝ) :=
  ∃ F : Cell L → Obs L, G = ∑ q, F q ∧ ∀ q, Envelope q n (F q) b B

theorem Small.nn (h : Small B n Y b) : 0 ≤ b := by
  obtain ⟨_,_,he⟩ := h
  exact (he 0).nn

theorem Watches.cost (h : Watches p B s n X a) (hB : 0 < B) (o : Cell L)
    (hg : Small B (n+6) Y b) :
    weightAt p B s n o * ‖visible o B Y X‖ ≤ rowPrice n * B^2 * b * a := by
  have ha := h.nn
  have hb := hg.nn
  obtain ⟨G,rfl,hl⟩ := hg
  let F (k : ℕ) (q : Cell L) := blockPart q B (G q) k
  have he : ∑ q, G q = ∑ k ∈ Finset.range (L+1), ∑ q, F k q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (block_sum q hB (G q)).symm
  rw [he,visible_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weightAt_nn _ _ _ _ _)).trans
  rw [Finset.mul_sum]
  have hh (k : ℕ) (_ : k ∈ Finset.range (L+1)) :
      weightAt p B s n o * ‖visible o B (∑ q, F k q) X‖ ≤
        (basePrice n*B^2*b*a)*invSphere k := by
    apply (h.layer hB o (F k) (fun q => (hl q).block hB k)).trans
    linarith only [mul_le_mul_of_nonneg_right (price_sum n k hb) (show 0 ≤ (B:ℝ)^2*a by positivity)]
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum]
  have hv : ∑ k ∈ Finset.range (L+1), invSphere k ≤ powerBill :=
    invSphere_sum.sum_le_tsum _ (fun k _ => by unfold invSphere; positivity)
  apply (mul_le_mul_of_nonneg_left hv (by unfold basePrice; positivity)).trans_eq
  unfold rowPrice; ring

end Scale
end Kitaev
