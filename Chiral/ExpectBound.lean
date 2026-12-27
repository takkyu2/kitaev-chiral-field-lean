module

public import Chiral.TopCorner

/-!
# Two-sided low-column estimates, including columns without a physical vacuum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

variable {a : ℝ}

theorem sandwich_diff (hr : ‖R‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ha : ‖Y-R‖ ≤ a) (X : Op d) :
    ‖star Y * X * Y - star R * X * R‖ ≤ 2*a*‖X‖ := by
  have he : star Y * X * Y - star R * X * R =
      star (Y-R) * X * Y + star R * (X*(Y-R)) := by rw [star_sub]; noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hg := ((contract_right hy _).trans (norm_mul_le (star (Y-R)) X))
  rw [norm_star] at hg
  have hk := ((contract_left ((norm_star R).le.trans hr) _).trans (norm_mul_le X (Y-R)))
  exact (add_le_add hg hk).trans ((add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg X))
    (mul_le_mul_of_nonneg_left ha (norm_nonneg X))).trans_eq (by ring))

theorem couple_star (h : IsStarProjection F) (R : Op d) : star (couple R F) = couple (star R) F := by
  rw [couple,couple,star_eq_conjTranspose,conjTranspose_kronecker,← star_eq_conjTranspose (plus F),
    (plus_proj h).isSelfAdjoint.star_eq]
  simp [plus,fromBlocks_conjTranspose,star_eq_conjTranspose]

theorem expectation_bound (h : IsStarProjection F) (hn : F.rank = 1)
    {W : Op (Duplex d)} (hw : W ∈ unitary _) (hr : ‖R‖ ≤ 1)
    (ha : ‖star W * couple R F - couple R F‖ ≤ a) (A : Op (d ⊕ d)) :
    ‖star R * (topLeft (channel (plus F) W A) - topLeft A) * R‖ ≤ 2*a*‖A‖ := by
  have hp := atom_plus h hn
  have he : F ≠ 0 := by intro hh; simp [hh] at hn
  have ht : ‖couple R F‖ ≤ 1 := (couple_norm h he R).le.trans hr
  have hu : ‖star W * couple R F‖ ≤ 1 :=
    (CStarRing.norm_coe_unitary_mul (star (⟨_,hw⟩ : unitary _)) (couple R F)).le.trans ht
  have hd : 0 ≤ a := (norm_nonneg _).trans ha
  have hv (X Y : Op d) : couple (X-Y) F = couple X F - couple Y F :=
    map_sub ((corner (plus_proj h)).comp upperCopy) _ _
  have hb := sandwich_diff ht hu ha (left A)
  rw [star_mul,star_star,couple_star h] at hb
  rw [mul_sub,sub_mul,← couple_norm h he,hv,channel_eq,top_tensor hp]
  conv_lhs => arg 1; rhs; rw [← slice_left hp A,top_tensor hp]
  rw [dress]
  simp only [mul_assoc] at hb ⊢
  exact hb.trans (by gcongr; exact NonUnitalStarAlgHom.norm_apply_le left A)

end Soft
end Kitaev
