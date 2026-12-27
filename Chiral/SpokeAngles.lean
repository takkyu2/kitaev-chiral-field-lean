module

public import Chiral.SpokePacket

/-!
# The factor minus one half on distinct transverse rays
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

theorem same_pair (L : ℕ) [NeZero L] (a : Axis) (p q : ℝ → ℝ) :
    pairing (L := L) (wavelet a true p) (wavelet a true q) =
    pairing (L := L) (wavelet 2 true p) (wavelet 2 true q) := by
  rw [pairing,pairing]
  symm
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (if amplitude (rebase a k) ≠ 0 then star (wavelet 2 true p (rebase a k)) *
    wavelet 2 true q (rebase a k) else 0) = _
  simp only [nonzero_base,wavelet,frac_base,ray,ite_true]
  rfl

theorem transverse_row (L : ℕ) [NeZero L] (p q : ℝ → ℝ)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    pairing (L := L) (wavelet a true p) (wavelet b true q) +
    pairing (L := L) (wavelet a true p) (wavelet c true q) =
    -pairing (L := L) (wavelet 2 true p) (wavelet 2 true q) := by
  have h := (by decide : ∀ a b c : Axis, a ≠ b → b ≠ c → c ≠ a →
    (Finset.univ : Finset Axis) = {a,b,c}) a b c hab hbc hca
  have hh := sum_pair (wavelet (L := L) a true p) q
  rw [h,Finset.sum_insert (by simp [hab,Ne.symm hca]),Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton,same_pair] at hh
  exact eq_neg_of_add_eq_zero_right hh

theorem transverse_pair (L : ℕ) [NeZero L] (p q : ℝ → ℝ) (hab : a ≠ b) :
    pairing (L := L) (wavelet b true p) (wavelet a true q) +
      (2:ℂ)⁻¹ * pairing (L := L) (wavelet a true p) (wavelet a true q) = 0 := by
  obtain ⟨c,hbc,hca⟩ := (by decide : ∀ a b : Axis, a ≠ b → ∃ c, b ≠ c ∧ c ≠ a) a b hab
  have h₀ := transverse_row L p q hab hbc hca
  have h₁ := transverse_row L p q hbc hca hab
  have h₂ := transverse_row L p q hca hab hbc
  rw [reflected_pair L a b] at h₀
  rw [reflected_pair L c a,reflected_pair L c b] at h₂
  rw [same_pair]
  linear_combination (h₀+h₁-h₂)/2

/-- The missing component in the orthogonal projection onto ray a. -/
def spare (a b : Axis) (p : ℝ → ℝ) (k : Cell L) :=
  wavelet b true p k + (2:ℂ)⁻¹ * wavelet a true p k

theorem spare_perp (L : ℕ) [NeZero L] (p q : ℝ → ℝ) (s : Bool) (hab : a ≠ b) :
    pairing (L := L) (spare a b p) (wavelet a s q) = 0 := by
  have h : pairing (L := L) (spare a b p) (wavelet a s q) =
      pairing (L := L) (wavelet b true p) (wavelet a s q) +
        (2:ℂ)⁻¹ * pairing (L := L) (wavelet a true p) (wavelet a s q) := by
    rw [pairing,pairing,pairing,← mul_div_assoc,← add_div,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [spare,star_add,star_mul,star_inv₀,star_ofNat]
    split <;> ring
  rw [h]
  cases s
  · rw [reflected_pair L b a,reflected_pair L a a true,common_pair,common_pair,
      mul_zero,add_zero]
  · exact transverse_pair L p q hab

end Defect.Spokes
end Kitaev
