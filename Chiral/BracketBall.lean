module

public import Chiral.WatchCost

/-!
# Pairing a ball with a whole layer of comparable radius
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

theorem paired_ball (hX : Piece (p,false) (k*B) X a)
    (hG : ∀ q, Piece (q,false) (k*B) (G q) b) :
    Piece (p,false) (3*k*B) (bracket X (∑ q, G q))
      ((↑(Propagation.cells p (2*k*B)).card:ℝ)*(2*a*b)) := by
  have he : bracket X (∑ q, G q) = ∑ q ∈ Propagation.cells p (2*k*B), bracket X (G q) := by
    simp only [bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    rw [cells_mem,mul_assoc,two_mul] at hq
    exact sub_eq_zero.mpr (hX.loc.far (hG q).loc (lt_of_not_ge hq)).eq
  rw [he]
  constructor
  · intro i hi d
    apply Commute.sum_left
    intro q hq
    have hx := widen hX.loc (show k*B ≤ 3*k*B by rw [mul_assoc]; omega)
    have hy : Local (p,false) (3*k*B) (G q) := by
      apply (hG q).loc.move
      have hv := cells_mem.mp hq
      rw [mul_assoc] at hv ⊢
      change rad p q + k*B ≤ _
      omega
    exact hx.comm hy i hi d
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro q _
  have ha := hX.nonneg
  exact (bracket_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hX.size (by norm_num)) (hG q).size
      (norm_nonneg _) (by positivity))

theorem paired_size (hB : 0 < B) (hk : 0 < k) (p : Cell L) :
    ((Propagation.cells p (2*k*B)).card:ℝ) ≤ 64*(k:ℝ)^2*B^2 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*k ≠ 0 by positivity)
  rw [hj]
  apply (covered_area _ hB _).trans_eq
  rw [show (j:ℝ)+1 = 2*k by exact_mod_cast hj.symm]; ring

theorem paired (hB : 0 < B) (hk : 0 < k) (hX : Piece (p,false) (k*B) X a)
    (hG : ∀ q, Piece (q,false) (k*B) (G q) b) (n : ℕ) :
    Envelope p n (bracket X (∑ q, G q)) (256*3^n*k^(n+2)*B^2*a*b) B := by
  have ha := hX.nonneg
  have hb := (hG p).nonneg
  have hh := paired_ball hX hG
  have hu := hh.size.trans (mul_le_mul_of_nonneg_right (paired_size hB hk p)
    (by positivity : 0 ≤ 2*a*b))
  apply Envelope.ball hh.loc (by positivity)
  · apply hu.trans
    have ht : 1 ≤ (3*(k:ℝ))^n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 3*k by omega))
    rw [mul_pow] at ht
    rw [pow_add (k:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (k:ℝ)^2*B^2*a*b by positivity),
      show 0 ≤ (k:ℝ)^2*B^2*a*b by positivity]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq
  push_cast
  rw [mul_pow,mul_pow,pow_add (k:ℝ)]
  ring

end Scale
end Kitaev
