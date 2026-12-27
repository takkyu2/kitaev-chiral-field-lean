module

public import Chiral.Compression

/-!
# Exact symmetry and finite differences of the spin resolvent
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

open scoped MatrixOrder

section Inverses
variable {d : Type} [Fintype d] [DecidableEq d] {A B U : Op d} {w : ℂ}

theorem off_real (ha : A.IsHermitian) (hw : w.im ≠ 0) : IsUnit (A - w • (1 : Op d)) := by
  have h : w ∉ spectrum ℂ A := by
    intro hn
    have e := (isHermitian_iff_isSelfAdjoint.mp ha).mem_spectrum_eq_re hn
    exact hw (by simpa using congrArg Complex.im e)
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
  simpa using h.neg

theorem inv_transport (ha : IsUnit A) (hb : IsUnit B) (he : U * A = B * U) :
    U * A⁻¹ = B⁻¹ * U := by
  have h := congrArg (fun T => B⁻¹ * T * A⁻¹) he
  rw [mul_assoc _ (U * _), mul_assoc U, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp ha),
    mul_one, ← mul_assoc _ B, nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hb), one_mul] at h
  exact h.symm

theorem continuous_inverse {X : Type} [TopologicalSpace X] {f : X → Op d}
    (hf : Continuous f) (h : ∀ x, IsUnit (f x)) : Continuous fun x => (f x)⁻¹ := by
  rw [continuous_iff_continuousAt]
  intro x
  simp only [nonsing_inv_eq_ringInverse]
  have ha : AnalyticAt ℂ (Ring.inverse : Op d → Op d) (f x) := analyticAt_inverse (h x).unit
  exact ha.continuousAt.comp hf.continuousAt

end Inverses

namespace Response
variable {L : ℕ} [NeZero L] {w : ℂ}

def green (K : Triple) (J κ : ℝ) (w : ℂ) (L : ℕ) [NeZero L] (h : Triple) :=
  (spinH K J h κ L - w • (1 : Obs L))⁻¹

def flip (b : Axis) (h : Triple) : Triple := fun a => if a = b then h a else -h a

theorem green_cont (hL : 2 ≤ L) (hw : w.im ≠ 0) (K : Triple) (J κ : ℝ) :
    Continuous (green K J κ w L) := by
  apply continuous_inverse
  · unfold spinH H
    fun_prop
  exact fun h => off_real (spinH_hermitian hL K J h κ) hw

theorem pair_mask (hl : Even L) (r : Cell L) (a p b : Axis) :
    Commute (pair (bond L r a) p) (mask (linearMask hl b)) := by
  simpa only [pair,bit_pair,cross_zero] using
    (field_cross hl (bond L r a).1 p b).mul_left (field_cross hl (bond L r a).2 p b)

theorem commute_static (hl : Even L) (K : Triple) (J κ : ℝ) (b : Axis) :
    Commute (spinH K J 0 κ L) (mask (linearMask hl b)) := by
  rw [spinH,H]
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,sub_zero]
  refine Commute.sub_left (Commute.add_left ?_ ?_) ((mask_comm (chirality_W L) _).smul_left _)
  · apply Commute.neg_left
    exact Commute.sum_left _ _ _ fun r _ => Commute.sum_left _ _ _ fun a _ =>
      (pair_mask hl r a a b).smul_left _
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun r _ => Commute.sum_left _ _ _ fun a _ =>
    Commute.sum_left _ _ _ fun p _ => pair_mask hl r a p b

theorem rotate_field (hl : Even L) (h : Triple) (b : Axis) :
    mask (linearMask hl b) * mag L h = mag L (flip b h) * mask (linearMask hl b) := by
  simp only [mag,Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := (component_cross hl a b).symm
  by_cases ha : a = b
  · rw [ite_eq_left ha,cross_zero] at he
    simp only [flip,ite_eq_left ha,he.eq]
  rw [ite_eq_right ha,cross_one] at he
  simp only [flip,ite_eq_right ha, he, Complex.ofReal_neg, neg_smul,smul_neg]

theorem rotate_spin (hl : Even L) (K : Triple) (J κ : ℝ) (h : Triple) (b : Axis) :
    mask (linearMask hl b) * spinH K J h κ L =
      spinH K J (flip b h) κ L * mask (linearMask hl b) := by
  rw [spinH_field K J h,spinH_field K J (flip b h),mul_sub,sub_mul,rotate_field,
    (commute_static hl K J κ b).eq]

theorem rotate_green (hL : 2 ≤ L) (hl : Even L) (hw : w.im ≠ 0)
    (K : Triple) (J κ : ℝ) (h : Triple) (b : Axis) :
    flat L * green K J κ w L (flip b h) * flat L = flat L * green K J κ w L h * flat L := by
  have hi : mask (linearMask hl b) * green K J κ w L h =
      green K J κ w L (flip b h) * mask (linearMask hl b) := by
    apply inv_transport (off_real (spinH_hermitian hL _ _ _ _) hw)
      (off_real (spinH_hermitian hL _ _ _ _) hw)
    rw [mul_sub,sub_mul,rotate_spin,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  have he := congrArg (fun T => flat L * T * flat L) hi
  rw [← mul_assoc (flat L) (mask _), flat_mask, mul_assoc (flat L) (_ * _),
      mul_assoc _ (mask _), mask_flat, ← mul_assoc] at he
  exact he.symm

end Response
end Kitaev
