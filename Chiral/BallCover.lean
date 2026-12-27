module

public import Chiral.Envelope

/-!
# A covering of a torus ball by a controlled number of smaller balls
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

variable {x y : ZMod L}

def marks (x : ZMod L) (B k : ℕ) :=
  Finset.univ.image (fun j : Bool × Fin (k+1) =>
    if j.1 then x - (↑(j.2.val * B) : ZMod L) else x + (↑(j.2.val * B) : ZMod L))

omit [NeZero L] in
theorem marks_card (x : ZMod L) (B k : ℕ) : (marks x B k).card ≤ 2*(k+1) := by
  apply Finset.card_image_le.trans
  simp

theorem marks_cover (hB : 0 < B) (h : ringDist x y ≤ k*B) :
    ∃ z ∈ marks x B k, ringDist z y ≤ B := by
  have part (d : ℕ) (hd : d ≤ k*B) : d/B < k+1 ∧
      ((d : ZMod L) - (↑(d/B*B) : ZMod L)).val ≤ B := by
    have he := Nat.mul_div_le d B
    rw [mul_comm] at he
    refine ⟨Nat.lt_succ_of_le ((Nat.div_le_div_right hd).trans_eq (Nat.mul_div_cancel k hB)),?_⟩
    rw [← Nat.cast_sub he,ZMod.val_natCast]
    apply (Nat.mod_le _ _).trans
    have hh := Nat.mod_add_div d B
    rw [mul_comm B] at hh
    have := Nat.mod_lt d hB
    omega
  rcases min_le_iff.mp h with h|h
  · obtain ⟨hh,he⟩ := part _ h
    refine ⟨_,Finset.mem_image.mpr ⟨(true,⟨_,hh⟩),Finset.mem_univ _,rfl⟩,
      (min_le_left _ _).trans ?_⟩
    simp only [ite_true]
    rw [ZMod.natCast_zmod_val,sub_right_comm] at he
    exact he
  obtain ⟨hh,he⟩ := part _ h
  refine ⟨_,Finset.mem_image.mpr ⟨(false,⟨_,hh⟩),Finset.mem_univ _,rfl⟩,
    (min_le_right _ _).trans ?_⟩
  simp only [Bool.false_eq_true,ite_false,← sub_sub]
  rwa [ZMod.natCast_zmod_val] at he

def net (p : Cell L) (B k : ℕ) := marks p.1 B k ×ˢ marks p.2 B k

omit [NeZero L] in
theorem net_card (p : Cell L) (B k : ℕ) : ((net p B k).card:ℝ) ≤ 4*((k:ℝ)+1)^2 := by
  rw [net,Finset.card_product]
  exact_mod_cast (Nat.mul_le_mul (marks_card p.1 B k) (marks_card p.2 B k)).trans_eq
    (by ring : 2*(k+1)*(2*(k+1)) = 4*(k+1)^2)

theorem net_cover (hB : 0 < B) (h : rad p q ≤ k*B) :
    ∃ z ∈ net p B k, rad z q ≤ B := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp h
  obtain ⟨x,hx,hx'⟩ := marks_cover hB hx
  obtain ⟨y,hy,hy'⟩ := marks_cover hB hy
  exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,max_le hx' hy'⟩

omit [NeZero L] in
theorem net_close (h : q ∈ net p B k) : rad p q ≤ k*B := by
  have he (x y : ZMod L) (hy : y ∈ marks x B k) : ringDist x y ≤ k*B := by
    obtain ⟨⟨b,j⟩,_,rfl⟩ := Finset.mem_image.mp hy
    have hh : ((↑(j.val * B) : ZMod L)).val ≤ k*B := by
      rw [ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt))
    cases b
    · apply (min_le_right _ _).trans
      simpa using hh
    apply (min_le_left _ _).trans
    simpa using hh
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact max_le (he _ _ hx) (he _ _ hy)

end Scale
end Kitaev
