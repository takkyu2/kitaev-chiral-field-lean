module

public import Chiral.MixRows
public import Chiral.MixWindow

/-!
# The localized hard generator kills two high-mode vacua up to the column defect
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths NormedSpace
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {L : ℕ} [NeZero L] {p : Cell L} {r s : ℕ} {a t : ℝ}
variable {B : Op (Pin L)} {C D : Pin L → Op d} {Y X R : Op d}

def Faint (C : Pin L → Op d) (B : Op (Pin L)) (p : Cell L) (r : ℕ) (Y : Op d) (a : ℝ) :=
  ∀ i ∈ pins p r, ‖row C B i * Y‖ ≤ a

theorem hard_vacuum (h : Pair C D) (hb : ‖Bᵀ‖ ≤ 1)
    (hc : Faint C B p r R a) (hd : EmptyRows D B R) :
    ‖mix C D (hardCore B p r)*R‖ ≤ (pins p r).card * a := by
  rw [hardCore,mix_hard,Matrix.smul_mul,Finset.sum_mul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have hh (i : Pin L) (hi : i ∈ pins p r) :
      ‖(row C Bᵀ i * row D B i + row C B i * row D Bᵀ i)*R‖ ≤ 2*a := by
    rw [add_mul,mul_assoc,hd i,mul_zero,zero_add,row_cross h,neg_mul,mul_assoc,norm_neg]
    have he := (row_norm (pair_legs h.swap) Bᵀ i).trans (by linarith : 2*‖Bᵀ‖ ≤ 2)
    exact (norm_mul_le _ _).trans (mul_le_mul he (hc _ hi) (norm_nonneg _) (by norm_num))
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hh))
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

omit [Nonempty d] in
theorem flow_small (h : star Y = -Y) (ht : 0 ≤ t) (R : Op d) :
    ‖flow Y t * R - R‖ ≤ t * ‖Y*R‖ := by
  have hd (u : ℝ) : HasDerivAt (fun s => flow Y s * R) (flow Y u * (Y*R)) u := by
    rw [← mul_assoc]
    exact (hasDerivAt_exp_smul_const Y u).mul_const _
  have he (u : ℝ) : ‖flow Y u * (Y*R)‖ = ‖Y*R‖ :=
    CStarRing.norm_coe_unitary_mul ⟨_,flow_unit h u⟩ _
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => flow Y s * R) (a := 0) (b := t) (f' := fun s => flow Y s * (Y*R))
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => (he s).le)
    _ (Set.right_mem_Icc.mpr ht)
  rwa [flow_zero,one_mul,sub_zero,mul_comm] at hh

omit [Nonempty d] in
theorem flow_small_star (h : star Y = -Y) (ht : 0 ≤ t) (R : Op d) :
    ‖star (flow Y t) * R - R‖ ≤ t * ‖Y*R‖ := by
  have he := CStarRing.norm_coe_unitary_mul (⟨_,flow_unit h t⟩ : unitary (Op d))
    (star (flow Y t)*R-R)
  rw [← he]
  change ‖flow Y t * _‖ ≤ _
  rw [mul_sub,← mul_assoc,(flow_unit h t).2,one_mul,norm_sub_rev]
  exact flow_small h ht _

end Shell
end Kitaev
