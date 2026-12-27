module

public import Chiral.SoftLift
public import Chiral.ClosedSlice

/-!
# Composition and scalar control for low-energy matches
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {H D X Y Z P Q V W : Obs L}
variable {F G : Frame (Space L)} {z w : ℂ} {t a b s e g : ℝ}

theorem ground_unit (hh : H.IsHermitian) (c : Chart H) (ht : E H 1 ≤ t) : ‖under c t‖ = 1 := by
  obtain ⟨F,hf⟩ := eigenbasis_exists hh
  let i : Fin (Fintype.card (Space L)) := ⟨0,Fintype.card_pos⟩
  have he := under_vector c t (hf.real_action i)
  rw [ite_eq_left (show E H (i.val+1) ≤ t from ht)] at he
  have hv : under c t ≠ 0 := by
    intro hz
    rw [hz,zero_mulVec] at he
    exact (WithLp.ofLp_eq_zero 2).ne.mpr (F.orthonormal.ne_zero i) he.symm
  have hp := under_proj c t
  have hm := norm_mul_le (under c t) (under c t)
  rw [hp.isIdempotentElem.eq] at hm
  exact le_antisymm (Swap.proj_norm hp)
    (le_of_mul_le_mul_left (by simpa using hm) (norm_pos_iff.mpr hv))

theorem compare_scalar (h : Matches P X Y z) (hp : IsStarProjection P) (hn : ‖P‖ = 1) :
    ‖z‖ ≤ ‖X‖ + ‖Y‖ := by
  have he : z • P = P*X*P-P*Y*P := by
    unfold Matches at h
    rw [mul_sub,sub_mul,sub_eq_zero,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      hp.isIdempotentElem.eq] at h
    rw [← h,add_sub_cancel_left]
  have hv := (norm_sub_le (P*X*P) (P*Y*P)).trans
    (add_le_add (Swap.compress_norm hp X) (Swap.compress_norm hp Y))
  rwa [← he,norm_smul,hn,mul_one] at hv

theorem merge_match (h : Matches P X Y z) (k : Matches P V W w) :
    Matches P (X+V) (Y+W) (z+w) := by
  unfold Matches at *
  rw [add_smul,show Y+W+(z • (1:Obs L)+w • (1:Obs L))-(X+V) =
    (Y+z • (1:Obs L)-X)+(W+w • (1:Obs L)-V) by abel,mul_add,add_mul,h,k,add_zero]

theorem change_match (h : Matches P X Y z) (k : Matches P X W w) :
    Matches P Y W (w-z) := by
  unfold Matches at *
  rw [sub_smul,show W+(w • (1:Obs L)-z • (1:Obs L))-Y =
    (W+w • (1:Obs L)-X)-(Y+z • (1:Obs L)-X) by abel,mul_sub,sub_mul,h,k,sub_zero]

theorem match_eq (c : Chart H) : Matches (under c t) X Y z ↔ EqualOn c t X (Y+z • 1) := by
  rw [Matches,EqualOn,mul_sub,sub_mul,sub_eq_zero,eq_comm]

theorem restrict_match {c : Chart H} (h : Matches (under c t) X Y z)
    (hh : H.IsHermitian) (hf : Diagonalizes H F) (hs : s ≤ t) : Matches (under c s) X Y z := by
  rw [match_eq] at *
  apply equal_on c hh hf
  exact fun i j hi hj => h.test hh (block_r hh hf i) (block_l hf j) (hi.trans hs) (hj.trans hs)

end Iteration
end Kitaev
