module

public import Chiral.BracketBall

/-!
# A uniform bilinear bound with exactly one factor of the area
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

variable {G : Cell L → Obs L}

def pairCost (n : ℕ) : ℝ := 3^n*2^(n+4)*2^(n+4)

theorem pairCost_nn (n : ℕ) : 0 ≤ pairCost n := by unfold pairCost; positivity

theorem pairCost_eq (k j n B : ℕ) (a b : ℝ) :
    256*3^n*((↑((k+1)*(j+1))):ℝ)^(n+2)*B^2*price (n+4) k a*price (n+4) j b =
      pairCost n*B^2*a*b*invSphere k*invSphere j := by
  unfold pairCost price invSphere
  push_cast
  rw [mul_pow,show n+4 = (n+2)+2 by omega,pow_add ((k:ℝ)+1) (n+2),pow_add ((j:ℝ)+1) (n+2)]
  field_simp
  ring

theorem bracket_parts (hB : 0 < B) (hX : Envelope p (n+4) X a B)
    (hG : ∀ q, Envelope q (n+4) (G q) b B) (k j : ℕ) :
    Envelope p n (bracket (blockPart p B X k) (∑ q, blockPart q B (G q) j))
      (pairCost n*B^2*a*b*invSphere k*invSphere j) B := by
  have hh := hX.block hB k
  have hg (q) := (hG q).block hB j
  rw [← pairCost_eq]
  exact paired hB (by positivity : 0 < (k+1)*(j+1))
    ⟨widen hh.loc (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),hh.size⟩
    (fun q => ⟨widen (hg q).loc (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),
      (hg q).size⟩) n

def bracketCost (n : ℕ) := pairCost n * powerBill * powerBill

theorem bracketCost_nn (n : ℕ) : 0 ≤ bracketCost n :=
  mul_nonneg (mul_nonneg (pairCost_nn _) powerBill_nn) powerBill_nn

theorem Envelope.bracket (hX : Envelope p (n+4) X a B) (hB : 0 < B)
    (hY : Small B (n+4) Y b) :
    Envelope p n (Frequency.bracket X Y) (bracketCost n*B^2*a*b) B := by
  have ha := hX.nn
  have hb := hY.nn
  obtain ⟨G,rfl,hG⟩ := hY
  let S := Finset.range (L+1)
  have he : Frequency.bracket X (∑ q, G q) = ∑ k ∈ S, ∑ j ∈ S,
      Frequency.bracket (blockPart p B X k) (∑ q, blockPart q B (G q) j) := by
    have hh : ∑ q, G q = ∑ j ∈ S, ∑ q, blockPart q B (G q) j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (block_sum q hB (G q)).symm
    conv => lhs; rw [hh,← block_sum p hB X]
    have hh' (X : ℕ → Obs L) (Y : Obs L) :
        Frequency.bracket (∑ k ∈ S, X k) Y = ∑ k ∈ S, Frequency.bracket (X k) Y := by
      simp only [Frequency.bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [hh']
    apply Finset.sum_congr rfl
    intro k _
    simp only [Frequency.bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [he]
  have ht := Envelope.sum (S := S) (fun k _ => Envelope.sum (S := S)
    (fun j _ => bracket_parts hB hX hG k j))
  apply ht.mono (by positivity) _ le_rfl
  have hv : ∑ j ∈ S, invSphere j ≤ powerBill :=
    invSphere_sum.sum_le_tsum _ (fun k _ => by unfold invSphere; positivity)
  have hu : 0 ≤ ∑ j ∈ S, invSphere j := Finset.sum_nonneg (fun j _ => by unfold invSphere; positivity)
  have hh := pairCost_nn n
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hv hu
    (by have := powerBill_nn; positivity)).trans_eq (by unfold bracketCost; ring)

end Scale
end Kitaev
