module

public import Chiral.LocalPoincare

/-!
# A summable commutator bound for remote generator centers
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SpinLimit
open Filter Paths Propagation Pauli Frequency Scale Continuation
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {p q : Cell L} {s k r n : ℕ}
variable {X Y V G : Obs L} {a b c t u v ε : ℝ} {W : Cell L → Obs L}

theorem cells_power (p : Cell L) (T : Finset (Cell L)) :
    ∑ q ∈ T, 1 / ((rad p q:ℝ)+1)^4 ≤ powerBill := by
  let f : Cell L → Index (Site L) := fun q => ((q,false),0)
  have h : Function.Injective f := fun i j he => congrArg (fun x : Index (Site L) => x.1.1) he
  have hh := sphere_power p (T.image f)
  rwa [Finset.sum_image h.injOn] at hh

theorem low_price (n k : ℕ) : 8 * factor k n ≤ layerPrice n k := by
  rw [factor,layerPrice,mul_pow, mul_assoc ((2:ℝ)^n),← pow_add,mul_assoc (512:ℝ)]
  have h : 1 ≤ (k:ℝ)+1 := by simp
  gcongr <;> first | omega | norm_num

theorem local_cost (hx : Watches p 1 0 5 X a) (hy : Envelope q 11 Y b 1) :
    ((rad p q:ℝ)+1)^5 * ‖bracket Y X‖ ≤ rowPrice 5 * b * a := by
  have ha := hx.nn
  have hb := hy.nn
  have hz : ∑ k ∈ Finset.range (L+1), bracket (blockPart q 1 Y k) X = bracket Y X := by
    simp only [bracket,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,block_sum q one_pos]
  rw [← hz]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.mul_sum]
  have he (k : ℕ) (_ : k ∈ Finset.range (L+1)) :
      ((rad p q:ℝ)+1)^5 * ‖bracket (blockPart q 1 Y k) X‖ ≤
        basePrice 5 * b * a * invSphere k := by
    have h' : Envelope q (5+6) Y b (↑(1:ℕ)) := by simpa using hy
    have hp := h'.block one_pos k
    have hh := hx.approach (o := q) one_pos (by simp) hp.loc
    rw [weightAt,Nat.sub_zero,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] at hh
    apply hh.trans
    have h₀ := zero_le_one.trans (one_factor (k+1) 5)
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (low_price 5 (k+1)) hp.size (norm_nonneg _) (by unfold layerPrice; positivity)) ha).trans
    apply (mul_le_mul_of_nonneg_right (price_sum 5 k hb) ha).trans_eq
    ring
  apply (Finset.sum_le_sum he).trans
  rw [← Finset.mul_sum]
  have hv : ∑ k ∈ Finset.range (L+1), invSphere k ≤ powerBill :=
    invSphere_sum.sum_le_tsum _ (fun k _ => by unfold invSphere; positivity)
  apply (mul_le_mul_of_nonneg_left hv (by unfold basePrice; positivity)).trans_eq
  unfold rowPrice; ring

def outerBill (a b : ℝ) := rowPrice 5 * b * a * powerBill

theorem far_cost (hx : Watches p 1 0 5 X a) (hw : ∀ q, Envelope q 11 (W q) b 1)
    {T : Finset (Cell L)} (ht : ∀ q ∈ T, r ≤ rad p q) :
    ((r:ℝ)+1) * ‖bracket (∑ q ∈ T, W q) X‖ ≤ outerBill a b := by
  have ha := hx.nn
  have hb := (hw p).nn
  have he : bracket (∑ q ∈ T, W q) X = ∑ q ∈ T, bracket (W q) X := by
    simp only [bracket,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  have h₀ := rowPrice_nn 5
  apply le_trans _ (mul_le_mul_of_nonneg_left (cells_power p T)
    (show 0 ≤ rowPrice 5 * b * a by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hh : (r:ℝ)+1 ≤ (rad p q:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (ht q hq) 1
  apply (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm _ (_^4),← mul_assoc,
    ← pow_succ]
  exact local_cost hx (hw q)

end SpinLimit
end Kitaev
