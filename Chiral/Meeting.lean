module

public import Chiral.Collect

/-!
# Interaction commutators lose two spatial moments in two dimensions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

open Real
variable {v g b : ℝ} {F : Frame (Space L)}

variable {f g₁ : ℕ → ℝ} {a c : ℝ}

def meet (r s : ℕ) (a b : ℝ) := 8*((r:ℝ)+s+1)^2*a*b

theorem sum_comm {α β : Type} (T : Finset α) (S : Finset β) (X : α → Obs L)
    (Y : β → Obs L) :
    bracket (∑ p ∈ T, X p) (∑ q ∈ S, Y q) = ∑ p ∈ T, ∑ q ∈ S, bracket (X p) (Y q) := by
  rw [bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  rfl

theorem meet_bound (hx : Piece (p,false) r A a) {Y : Cell L → Obs L}
    (hy : ∀ q, Piece (q,false) s (Y q) b) :
    Piece (p,false) (r+2*s) (∑ q, bracket A (Y q)) (meet r s a b) := by
  let T := cells p (r+s)
  have he : (∑ q, bracket A (Y q)) = ∑ q ∈ T, bracket A (Y q) := by
    apply (Finset.sum_subset (Finset.subset_univ T) _).symm
    intro q _ hq
    have hh := lt_of_not_ge (mt (cells_mem (q := q) (p := p) (r := r+s)).mpr hq)
    exact sub_eq_zero.mpr (hx.loc.far (hy q).loc hh).eq
  rw [he]
  have ha := hx.nonneg
  have hb := (hy p).nonneg
  constructor
  · intro j hj d
    apply Commute.sum_left
    intro q hq
    have hqp : rad p q ≤ r+s := cells_mem.mp hq
    have hu : Local (p,false) (r+2*s) (Y q) :=
      (hy q).loc.move (show rad p q+s ≤ r+2*s by omega)
    exact ((widen hx.loc (Nat.le_add_right _ _)).comm hu) j hj d
  apply (norm_sum_le _ _).trans
  have hh (q) : ‖bracket A (Y q)‖ ≤ 2*a*b :=
    (bracket_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.size (by norm_num))
      (hy q).size (norm_nonneg _) (by positivity))
  apply (Finset.sum_le_card_nsmul _ _ _ (fun q _ => hh q)).trans
  rw [nsmul_eq_mul]
  have ht : (T.card:ℝ) ≤ 4*((r:ℝ)+s+1)^2 := by exact_mod_cast cells_card p (r+s)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*a*b)).trans_eq
    (by unfold meet; ring)

theorem Layer.comm (ha : Layer A r a) (hb : Layer B s b) :
    Layer (bracket A B) (r+2*s) (meet r s a b) := by
  obtain ⟨X,rfl,hx⟩ := ha
  obtain ⟨Y,rfl,hy⟩ := hb
  exact ⟨fun p => ∑ q, bracket (X p) (Y q),sum_comm _ _ _ _,fun p => meet_bound (hx p) hy⟩

theorem meet_moment (ha : 0 ≤ a) (hb : 0 ≤ b) (r s p : ℕ) :
    meet r s a b * (((r+2*s:ℕ):ℝ)+1)^p ≤
      8*2^p * ((a*((r:ℝ)+1)^(p+2)) * (b*((s:ℝ)+1)^(p+2))) := by
  have hh : (r:ℝ)+s+1 ≤ ((r:ℝ)+1)*(s+1) := by nlinarith
  have hk : ((r+2*s:ℕ):ℝ)+1 ≤ 2*(((r:ℝ)+1)*(s+1)) := by push_cast; nlinarith
  unfold meet
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by norm_num : (0:ℝ) ≤ 8))
    ha) hb) (pow_le_pow_left₀ (by positivity) hk p) (by positivity) (by positivity)).trans_eq
  simp only [mul_pow,pow_add]; ring

def commuteCost (f g : ℕ → ℝ) (p : ℕ) := 8*2^p*(f (p+2)*g (p+2))

theorem Rapid.comm (ha : Rapid A f) (hb : Rapid B g₁) :
    Rapid (bracket A B) (commuteCost f g₁) := by
  have hf := ha.nonneg
  obtain ⟨α,T,X,R,w,rfl,hl,hx⟩ := ha
  obtain ⟨β,S,Y,U,z,rfl,hm,hy⟩ := hb
  refine ⟨α × β,T ×ˢ S,fun i => bracket (X i.1) (Y i.2),fun i => R i.1 + 2*U i.2,
    fun i => meet (R i.1) (U i.2) (w i.1) (z i.2),?_,?_,?_⟩
  · rw [sum_comm,Finset.sum_product]
  · intro i hi
    exact (hl _ (Finset.mem_product.mp hi).1).comm (hm _ (Finset.mem_product.mp hi).2)
  intro p
  unfold commuteCost
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul (hx (p+2)) (hy (p+2))
    (Finset.sum_nonneg (fun j hj => mul_nonneg (hm j hj).nonneg (by positivity)))
    (hf _)) (by positivity : (0:ℝ) ≤ 8*2^p))
  rw [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => meet_moment (hl i hi).nonneg (hm j hj).nonneg _ _ _)

end Propagation
end Kitaev
