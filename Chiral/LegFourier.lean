module

public import Chiral.LegAction

/-!
# The centered Fourier transform of a spin leg at a general bond
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

def coeff (a : Axis) (k p : Cell L) := wave (-p) (rebase a k) / (L:ℂ)
def transform (a : Axis) (F : Cell L → Op d) (k : Cell L) := ∑ p, coeff a k p • F p
def spinMode (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (b : Bool) := transform a (localLeg U f i a b)
def phase (k : Cell L) (b : Bool) := if b then star (amplitude k) else amplitude k

omit [NeZero L] in
theorem rebase_neg (a : Axis) (k : Cell L) : rebase a (-k) = -rebase a k := by
  fin_cases a <;> simp [rebase] <;> abel

theorem coeff_neg (a : Axis) (k p : Cell L) : coeff a (-k) p = star (coeff a k p) := by
  simp [coeff,rebase_neg,wave,root_neg,star_div₀]

theorem coeff_orth (a : Axis) (k l : Cell L) :
    ∑ p, star (coeff a k p) * coeff a l p = if k = l then 1 else 0 := by
  have he := congrArg (fun B : Op (Cell L) => B (rebase a l) (rebase a k)) (basis_unit (L := L)).2
  have hi : rebase a l = rebase a k ↔ k = l :=
    ⟨fun h => ((rebase_invol a).injective h).symm,fun h => congrArg _ h.symm⟩
  rw [← Equiv.sum_comp (Equiv.neg (Cell L))]
  simp only [Matrix.mul_apply,Matrix.star_apply,Grid.basis,of_apply,Matrix.one_apply,hi] at he
  simpa only [Equiv.neg_apply,coeff,neg_neg,wave,mul_comm] using he

omit [Fintype d] [DecidableEq d] in
theorem transform_zero (a : Axis) (F : Cell L → Op d) :
    (L:ℂ)⁻¹ • (∑ k, transform a F k) = F 0 := by
  have ht (p : Cell L) : ∑ k : Cell L, coeff a k p = if p = 0 then (L:ℂ) else 0 := by
    have he := Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a)) (wave (-p))
    rw [wave_orth] at he
    unfold coeff
    rw [← Finset.sum_div]
    change (∑ k : Cell L, wave (-p) (rebase a k)) = _ at he
    simp [he,ite_div,sq,NeZero.ne L]
  unfold transform
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,ht,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L:ℂ) ≠ 0)]

omit [Fintype d] [DecidableEq d] in
theorem transform_translate (a : Axis) (F : Cell L → Op d) (r k : Cell L) :
    transform a (fun p => F (p+r)) k = wave r (rebase a k) • transform a F k := by
  unfold transform
  rw [Finset.smul_sum,← Equiv.sum_comp (Equiv.addRight r) (fun p =>
    wave r (rebase a k) • coeff a k p • F p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Equiv.coe_addRight,coeff,coeff,smul_smul,← mul_div_assoc,← wave_add,
    show r + -(p+r) = -p by abel]

theorem phases (a : Axis) (b : Bool) (k : Cell L) :
    ∑ j, wave (move L a j b) (rebase a k) = phase k b := by
  have h : ∑ j, wave (shift L a j) (rebase a k) = amplitude k := by
    simp only [shift,sub_eq_add_neg,wave_add,← Grid.wave_star,← Finset.sum_mul]
    have he (k : Cell L) : ∑ j, wave (offset L j) k = amplitude k := by
      simp [Fin.sum_univ_three,offset,wave,amplitude]; ring
    rw [he,← amp_rebase,rebase_invol a k]
  cases b <;> simp only [move,phase,Bool.false_eq_true,ite_false,ite_true,← Grid.wave_star,← star_sum,h]

theorem mode_action (hu : Legs U) (hf : Silent i f) (e : ℝ)
    (a : Axis) (b : Bool) (k : Cell L) :
    action (free U e) (spinMode U f i a b k) =
      (rate b * phase k b) • spinMode U f i a (!b) k := by
  have h := fun j => transform_translate a (localLeg U f i a (!b)) (move L a j b) k
  unfold transform at h
  simp only [spinMode,transform,map_sum,map_smul,action_leg hu hf,
    smul_comm (coeff _ _ _) (rate b),← Finset.smul_sum,mul_smul]
  congr 1
  simp only [Finset.smul_sum (s := (Finset.univ : Finset Axis))]
  rw [Finset.sum_comm]
  simp only [h,← Finset.sum_smul,phases]

end Bath

end Defect
end Kitaev
