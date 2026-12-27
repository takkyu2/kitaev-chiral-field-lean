module

public import Chiral.CommonArm

/-!
# A common wave packet and a transverse packet for each ray of the star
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

/-- False selects the common channel. True selects the component perpendicular
    to the common channel on each energy shell. -/
def ray (a : Axis) (s : Bool) (k : Cell L) : ℂ :=
  if s then armVector a k - (energyFrac k:ℂ) else 1

def wavelet (a : Axis) (s : Bool) (p : ℝ → ℝ) (k : Cell L) :=
  (p (energyFrac k):ℂ) * ray a s k

theorem ray_sum (k : Cell L) : ∑ a, ray a true k = 0 := by
  simp only [ray,ite_true,Finset.sum_sub_distrib,arm_sum,Finset.sum_const,Finset.card_univ,
    Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sub_self]

theorem reflected (a : Axis) (s : Bool) (p : ℝ → ℝ) (k : Cell L) :
    wavelet a s p (-k) = star (wavelet a s p k) := by
  have hn : energyFrac (-k) = energyFrac k := congrArg (· / 3) (rho_neg k)
  cases s <;> simp [wavelet,ray,arm_neg,hn]

theorem reflected_pair (L : ℕ) [NeZero L] (a b : Axis) (s u : Bool) (p q : ℝ → ℝ) :
    pairing (L := L) (wavelet a s p) (wavelet b u q) =
      pairing (L := L) (wavelet b u p) (wavelet a s q) := by
  rw [pairing,pairing,← Equiv.sum_comp (Equiv.neg (Cell L))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Equiv.neg_apply,reflected,star_star,amplitude_neg,ne_eq,star_eq_zero]
  split
  · simp only [wavelet,star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  · rfl

theorem sum_pair (v : Cell L → ℂ) (p : ℝ → ℝ) :
    ∑ a, pairing v (wavelet a true p) = 0 := by
  simp only [pairing,← Finset.sum_div]
  rw [Finset.sum_comm]
  suffices h : ∀ k : Cell L, (∑ a, if amplitude k ≠ 0 then
      star (v k) * wavelet a true p k else 0) = 0 by simp only [h,Finset.sum_const_zero,zero_div]
  intro k
  by_cases hk : amplitude k = 0
  · simp [hk]
  simp only [hk,ne_eq,not_false_eq_true,ite_true,wavelet,← Finset.mul_sum,ray_sum,mul_zero]

theorem common_pair (L : ℕ) [NeZero L] (a b : Axis) (p q : ℝ → ℝ) :
    pairing (L := L) (wavelet a false p) (wavelet b true q) = 0 := by
  have he (j : Axis) :
      pairing (L := L) (wavelet a false p) (wavelet j true q) =
        pairing (L := L) (wavelet a false p) (wavelet 2 true q) := by
    rw [pairing,pairing]
    symm
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol j))]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    change (if amplitude (rebase j k) ≠ 0 then star (wavelet a false p (rebase j k)) *
      wavelet 2 true q (rebase j k) else 0) = _
    simp only [nonzero_base,wavelet,frac_base,ray,Bool.false_eq_true,ite_false,ite_true]
    rfl
  have h := sum_pair (wavelet (L := L) a false p) q
  simp only [he,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [he]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end Defect.Spokes
end Kitaev
