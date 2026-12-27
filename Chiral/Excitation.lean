module

public import Chiral.LocalBand

/-!
# One excitation at any spectral value of the Majorana magnitude
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {Z V W : Op d} {G P R : Op n} {t : ℝ}

omit [DecidableEq n] [DecidableEq d] in
theorem row_support (hz : ∀ i, Commute (U i) Z) (hv : Z * V = V) (P : Op n) (i : n) :
    Z * (row U P i * V) = row U P i * V := by
  have hc : Commute (row U P i) Z :=
    Commute.sum_left _ _ _ fun j _ => (hz j).smul_left _
  rw [← mul_assoc,← hc.eq,mul_assoc,hv]

theorem Legs.lower_one (hu : Legs U) (hp : Polar P) (hz : ∀ i, Commute (U i) Z)
    (hv : Z * V = V) (hne : V ≠ 0) (he : form U P * V = V) :
    ∃ W, Z * W = W ∧ W ≠ 0 ∧ form (star U) P * W = 0 := by
  have ht : ¬ Swap.EmptyRows U P V := fun h => hne (he.symm.trans ((Swap.empty_iff hp).mp h))
  rw [Swap.EmptyRows,not_forall] at ht
  obtain ⟨i,hi⟩ := ht
  refine ⟨_,row_support hz hv P i,hi,?_⟩
  have hh := congrArg (· * V) (hp.ladder hu i)
  rwa [sub_mul,mul_assoc,he,mul_assoc,sub_eq_self] at hh

theorem Legs.vacuum_left (hu : Legs U) (ha : star G = G) (ht : Gᵀ = -G) (hi : IsUnit G)
    (hw : form U (occupation G) * W = 0) :
    form U G * W = floorEnergy G • W := by
  have hm := order_of_norm (isHermitian_iff_isSelfAdjoint.mpr (mag_nonneg G).isSelfAdjoint)
    (le_refl ‖magnitude G‖)
  have hh := hu.excess_upper ha ht hi hm
  have hv := sub_nonneg.mpr (hu.vacuum_bound ha ht)
  have hzero : (form U G - floorEnergy G • (1:Op d)) * W = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [zero_mulVec,← mulVec_mulVec]
    apply kernel_order hv hh
    rw [mulVec_mulVec,Matrix.smul_mul,hw,smul_zero,zero_mulVec]
  rwa [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at hzero

omit [DecidableEq d] [DecidableEq n] [Fintype d] in
theorem row_scale (U : n → Op d) (R : Op n) (s : ℝ) (i : n) :
    row U (s • R) i = s • row U R i := by
  simp only [row,Matrix.smul_apply,smul_assoc,Finset.smul_sum]

omit [DecidableEq d] [DecidableEq n] [Fintype d] in
theorem row_difference (U : n → Op d) (R G : Op n) (i : n) :
    row U (R-G) i = row U R i - row U G i := by
  simp only [row,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem annihilate (ha : star G = G) (ht : Gᵀ = -G) (hi : IsUnit G)
    (hw : form U (occupation G) * W = 0) (R : Op n) (i : n) :
    row U (R * G) i * W = -(row U (R * magnitude G) i * W) := by
  have he := (Swap.empty_iff (occupation_polar ha ht hi)).mpr hw
  have hh : row U (R * magnitude G * occupation G) i * W = 0 := by
    rw [row_mul]
    simp only [Finset.sum_mul,Matrix.smul_mul,show ∀ k, row U (occupation G) k * W = 0 from he,
      smul_zero,Finset.sum_const_zero]
  have hg : G = (2:ℝ) • (magnitude G * occupation G) - magnitude G := by
    rw [fill_product ha hi,add_sub_cancel_left]
  calc
    _ = row U (R * ((2:ℝ) • (magnitude G * occupation G) - magnitude G)) i * W :=
      congrArg (fun A => row U (R*A) i * W) hg
    _ = _ := by rw [mul_sub,Matrix.mul_smul,← mul_assoc,row_difference,row_scale,
      sub_mul,Matrix.smul_mul,hh,smul_zero,zero_sub]

theorem Legs.raise_one (hu : Legs U) (ha : star G = G) (ht : Gᵀ = -G) (hi : IsUnit G)
    (hw : form U (occupation G) * W = 0)
    (hr : R * magnitude G = t • R) (i : n) :
    form (star U) G * (row U R i * W) = (floorEnergy G + 2*t) • (row U R i * W) := by
  have he := congrArg (· * W) (hu.row_move R G i)
  rw [sub_mul,mul_assoc,hu.vacuum_left ha ht hi hw,Matrix.mul_smul,mul_assoc,
    ht,sub_neg_eq_add,← two_smul ℝ,Matrix.mul_smul,row_scale,Matrix.smul_mul,
    annihilate ha ht hi hw,hr,row_scale,Matrix.smul_mul,smul_neg,smul_smul] at he
  rw [add_smul]
  rw [eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp he).symm]
  abel

theorem Legs.excited (hu : Legs U) (ha : star G = G) (ht : Gᵀ = -G) (hi : IsUnit G)
    (hz : ∀ i, Commute (U i) Z) (hv : Z * W = W) (hn : W ≠ 0)
    (hw : form U (occupation G) * W = 0)
    (hr : R * magnitude G = t • R) (hs : Rᵀ = R) (hc : R.trace ≠ 0) :
    ∃ V, Z * V = V ∧ V ≠ 0 ∧ form (star U) G * V = (floorEnergy G + 2*t) • V := by
  have he : ∃ i, row U R i * W ≠ 0 := by
    by_contra! h
    have hh : form U R * W = 0 := by
      rw [form_row]
      simp only [Matrix.smul_mul,Finset.sum_mul,mul_assoc,h,mul_zero,Finset.sum_const_zero,smul_zero]
    rw [hu.sym hs,Matrix.smul_mul,Matrix.smul_mul,one_mul] at hh
    exact (smul_ne_zero (by norm_num : (2:ℂ)⁻¹ ≠ 0) (smul_ne_zero hc hn)) hh
  obtain ⟨i,hh⟩ := he
  exact ⟨_,row_support hz hv R i,hh,hu.raise_one ha ht hi hw hr i⟩

end Majorana
end Kitaev
