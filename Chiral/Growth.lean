module

public import Chiral.FluxCost

/-!
# Determinant growth controlled by a single positive majorant
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace FluxBound
open scoped MatrixOrder
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B R S V U : Op ι}

omit [Fintype ι] [DecidableEq ι] in
theorem pd_of_le (ha : A.PosDef) (hab : A ≤ B) : B.PosDef := by
  simpa using ha.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hab))

theorem ld_mono (ha : A.PosDef) (hab : A ≤ B) : ld A ≤ ld B := by
  have hb := pd_of_le ha hab
  obtain ⟨W,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (nonneg_iff_posSemidef.mpr hb.posSemidef)
  have hu : IsUnit W := isUnit_of_mul_isUnit_right (hw ▸ hb.isUnit : IsUnit (star W * W))
  have hi := mul_nonsing_inv W (det_unit hu)
  have ht := ld_tangent (E := A-B) ha hi (by rw [← hw, add_sub_cancel])
  have h : tr ((A-B) * (W⁻¹ * star W⁻¹)) ≤ 0 := by
    have hd := tr_mono (dress_mono (star W⁻¹) (sub_nonpos.mpr hab))
    rw [dress,star_star, mul_assoc,tr_cyc, mul_assoc] at hd
    simpa [dress,tr] using hd
  rw [ld_congr hb hi hw]
  linarith

theorem ld_unitary (hu : U ∈ unitary (Op ι)) : ld U = 0 := by
  have h := ld_congr (A := (1 : Op ι)) PosDef.one hu.2 hu.1.symm
  have ho : ld (1 : Op ι) = 0 := by simp [ld]
  linarith

theorem left_unit (hu : U ∈ unitary (Op ι)) : IsUnit U :=
  isUnit_of_mul_isUnit_left (show IsUnit (U*star U) from hu.2 ▸ isUnit_one)

theorem left_ld (hu : U ∈ unitary (Op ι)) (h : IsUnit A) : ld (U*A) = ld A := by
  rw [ld_mul (left_unit hu) h, ld_unitary hu, zero_add]

theorem ld_twice (h : IsUnit A) :
    ld (A + A) = Fintype.card ι * log 2 + ld A := by
  rw [← two_smul ℂ A, ld,det_smul,norm_mul,norm_pow, Real.log_mul
    (pow_ne_zero _ (by norm_num)) (norm_ne_zero_iff.mpr (det_unit h).ne_zero),
    Real.log_pow]
  norm_num [ld]

def volumeLog (B : Op ι) := ld (1 + star B * B)

theorem pd_plus (B : Op ι) : (1 + star B * B).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)

/-- One extra layer of a product costs at most the expansive log-volume. -/
theorem volume_step (hR : 1 ≤ R) (hS : S ≤ 1) (hp : S.PosDef) (hi : R*S = 1)
    (hv : star V * V ≤ R) (B : Op ι) :
    volumeLog (V * B) ≤ ld R + volumeLog B := by
  have hd := dress_mono (star B) hv
  rw [dress,dress,star_star,← mul_assoc] at hd
  have hc : star (V * B) * (V * B) ≤ star B * R * B := by
    rw [star_mul]; simpa only [mul_assoc] using hd
  have hh : (S + B * star B).PosDef :=
    hp.add_posSemidef (posSemidef_self_mul_conjTranspose B)
  unfold volumeLog
  calc
    _ ≤ ld (1 + star B * R * B) := ld_mono (pd_plus _) (add_le_add_right hc _)
    _ = ld (R * (S + B * star B)) := by
      rw [ld,ld, mul_add,hi,mul_assoc (star B),det_one_add_mul_comm, mul_assoc R]
    _ = ld R + ld (S + B * star B) := ld_mul (pd_of_le PosDef.one hR).isUnit hh.isUnit
    _ ≤ ld R + ld (1 + B * star B) :=
      add_le_add_right (ld_mono hh (add_le_add_left hS _)) _
    _ = _ := by simp only [ld,det_one_add_mul_comm B]

theorem volume_growth (hR : 1 ≤ R) (hS : S ≤ 1) (hp : S.PosDef) (hi : R*S = 1)
    (hv : star V * V ≤ R) (n : ℕ) :
    volumeLog (V ^ n) ≤ Fintype.card ι * log 2 + n * ld R := by
  induction n with
  | zero =>
    simp only [pow_zero,volumeLog,star_one,mul_one,ld_twice isUnit_one]
    simp [ld]
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ]
    linarith only [volume_step hR hS hp hi hv (V ^ n),ih]

/-- A uniform bound for the logarithmic characteristic polynomial on the circle. -/
theorem ld_boundary (hu : U ∈ unitary (Op ι)) (h : IsUnit (U - A)) :
    2 * ld (U - A) ≤ Fintype.card ι * log 2 + volumeLog A := by
  have he : star (U-A) * (U-A) ≤ (1 + star A * A) + (1 + star A * A) := by
    rw [← sub_nonneg, show (1 + star A * A) + (1 + star A * A) - star (U-A) * (U-A) =
        star (U+A) * (U+A) by
      rw [star_sub,star_add,← hu.1]
      noncomm_ring]
    exact star_mul_self_nonneg _
  have hd := (posSemidef_conjTranspose_mul_self (U-A)).posDef_iff_isUnit.mpr (h.star.mul h)
  simpa only [← star_eq_conjTranspose,ld_mul h.star h,ld_star,
    ld_twice (pd_plus A).isUnit, volumeLog,two_mul] using ld_mono hd he

end FluxBound
end Kitaev
