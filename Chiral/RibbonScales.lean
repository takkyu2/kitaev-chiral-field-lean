module

public import Chiral.RibbonError
public import Chiral.RibbonCommon
public import Chiral.Explicit

/-!
# Square-root strip widths on arbitrarily large tori
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology Paths FluxBound Majorana Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {A B X Y : Obs L} {I : Finset (Site L)} {ε δ : ℝ}
variable {p q u v : Cell L} {a b : Bool} {s r n R : ℕ} {g k : Gauge L}
variable {x y m : ℝ} {P Q T : Obs L} {f : Bool → Bit}

/-- The cut separation conditions and a uniform polynomial control of the volume. -/
structure Scales (L n : ℕ) : Prop where
  small : n ≤ L
  distant : n*4+2 + 2 + (n*4+2) < L/2
  volume : (L:ℝ)+1 ≤ ((n:ℝ)+1)^2

omit [NeZero L] in
theorem square_scales (hL : 400 ≤ L) : Scales L (Nat.sqrt L) := by
  have h₁ := Nat.sqrt_le L
  have h₂ := Nat.lt_succ_sqrt L
  have h : 20 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by simpa using hL)
  refine ⟨Nat.sqrt_le_self _,?_,?_⟩
  · have he : 16*Nat.sqrt L+14 ≤ L := by nlinarith
    omega
  exact_mod_cast (show L+1 ≤ (Nat.sqrt L+1)^2 by simpa [sq] using h₂)

omit [NeZero L] in
theorem Scales.cut (h : Scales L n) : n*4+2 < L/2 := by have := h.distant; omega

omit [NeZero L] in
theorem Scales.side (h : Scales L n) : (L:ℝ) ≤ ((n:ℝ)+1)^2 :=
  (le_add_of_nonneg_right zero_le_one).trans h.volume

theorem Scales.bound (h : Scales L n) (x y m : ℝ) :
    4 * (Fintype.card (Pin L):ℝ)^2 * SignApprox.err (bulkGap x y m / 32) n ≤
      estimate (Patch.rate x y m) n := by
  have hc : (Fintype.card (Pin L):ℝ) = 2*(L:ℝ)^2 := by
    simp [Pin,Cell,ZMod.card]
    ring
  have ht : Patch.rate x y m ≤ (bulkGap x y m/32)^2 := by
    unfold Patch.rate
    linarith [sq_nonneg (bulkGap x y m/32)]
  rw [hc,SignApprox.err]
  calc
    _ ≤ 4 * (2*(((n:ℝ)+1)^2)^2)^2 *
        (2*((n:ℝ)+1) * Real.exp (-(Patch.rate x y m * n))) := by
      rw [neg_mul]
      gcongr
      · exact h.side
      · linarith
    _ = _ := by unfold estimate; ring

omit [NeZero L] in
theorem Scales.split (h : Scales L n) (x y m : ℝ) :
    spinWidth (exchange x y) m L ≤ estimate (Patch.rate x y m) n := by
  have ht : 0 ≤ Patch.rate x y m := by unfold Patch.rate; positivity
  have hn : (n:ℝ)+1 ≥ 1 := by simp
  have ha : (L:ℝ)^2 ≤ ((n:ℝ)+1)^9 :=
    (pow_le_pow_left₀ (by positivity) h.side 2).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by decide))
  simp [spinWidth,spinRate,exchange,estimate]
  rw [mul_assoc]
  gcongr
  exact h.small

end Ribbon
end Kitaev
