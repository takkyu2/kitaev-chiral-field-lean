module

public import Chiral.Count
public import Chiral.SpinLift
public import Chiral.Generator

/-!
# Clifford legs from a tree of Pauli paths
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths
open Majorana FluxBound
open scoped MatrixOrder

variable {L : ℕ} [NeZero L]

def leg : Pin L → Obs L :=
  Sum.elim stem fun r => Complex.I • (stem r * az r)

def sector (g : Gauge L) := joint loopCheck g

theorem sector_proj (g : Gauge L) : IsStarProjection (sector g) :=
  (loop_checks L).joint_proj g

theorem sector_herm (g : Gauge L) : (sector g).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (sector_proj g).isSelfAdjoint

theorem path_sector {i j : Cell L} {A : Obs L} (h : Path i j A)
    (g : Gauge L) : Commute A (sector g) :=
  joint_commute fun _ => ((loop_path _ _).comm h).symm

theorem az_sector (i : Cell L) (g : Gauge L) : Commute (az i) (sector g) := by
  apply joint_commute
  intro k
  simpa [loopCheck] using ((loop_path k.1 k.2).dimer i).symm

theorem leg_sector (g : Gauge L) (i : Pin L) : Commute (leg i) (sector g) := by
  cases i with
  | inl i => exact path_sector (stem_path _) _
  | inr i => exact ((path_sector (stem_path _) _).mul_left (az_sector i g)).smul_left _

theorem form_sector (g : Gauge L) (P : Op (Pin L)) :
    Commute (form leg P) (sector g) :=
  form_commutes (sector_herm g) (leg_sector g) P

theorem seg_swap (i j : Cell L) :
    segment j i = sign₂ (1+δ i j) • segment i j := by
  have he := (segment_path i j).adjoint
  simpa only [segment,star_mul,star_star] using he

theorem seg_ne (i j : Cell L) (h : i ≠ j) : segment j i = -segment i j := by
  rw [seg_swap]
  simp [δ,h]

theorem seg_dimer (i j : Cell L) :
    az i * segment i j = segment j i * az i := by
  rw [((segment_path i j).dimer i).symm,δ_self,δ_symm j i,seg_swap i j,Matrix.smul_mul]

theorem leg_AA (i j : Cell L) :
    star (leg (Sum.inl i)) * leg (Sum.inl j) = segment i j := rfl

theorem leg_AB (i j : Cell L) :
    star (leg (Sum.inl i)) * leg (Sum.inr j) = Complex.I • (segment i j * az j) := by
  simp [leg,segment,mul_assoc]

theorem leg_BA (i j : Cell L) :
    star (leg (Sum.inr i)) * leg (Sum.inl j) = (-Complex.I) • (segment j i * az i) := by
  have he : star (az i) = az i := (az_reflect _).herm.eq
  simp only [leg,Sum.elim_inl,Sum.elim_inr,star_smul,star_mul,he,Matrix.smul_mul,
    mul_assoc,Complex.star_def,Complex.conj_I]
  rw [← seg_dimer]
  rfl

theorem leg_BB (i j : Cell L) :
    star (leg (Sum.inr i)) * leg (Sum.inr j) = segment j i * (az i * az j) := by
  change star (leg (Sum.inr i)) * (Complex.I • (leg (Sum.inl j) * az j)) = _
  rw [Matrix.mul_smul,← mul_assoc,leg_BA,Matrix.smul_mul,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul,mul_assoc]

theorem legs (L : ℕ) [NeZero L] : Legs (leg (L := L)) where
  unit i := by
    cases i with
    | inl i => exact (stem_path _).unit
    | inr i =>
      have hu := (unitary (Obs L)).mul_mem (stem_path i).unit (az_reflect i).unit
      change Complex.I • (stem i * az i) ∈ unitary (Obs L)
      constructor <;> simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,hu.1,hu.2,
        smul_smul,Complex.star_def,Complex.conj_I,mul_neg,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  skew i j h := by
    cases i <;> cases j
    · simp only [ne_eq,Sum.inl.injEq] at h
      rw [leg_AA,leg_AA,seg_ne _ _ h,neg_neg]
    · rw [leg_AB,leg_BA,neg_smul,neg_neg]
    · rw [leg_BA,leg_AB,neg_smul]
    · simp only [ne_eq,Sum.inr.injEq] at h
      rw [leg_BB,leg_BB,seg_ne _ _ h,neg_mul,(az_az _ _).eq]

omit [NeZero L] in
theorem shift_real (a : Bool) (g : Gauge L) : star (shift L a g) = (shift L a g)ᵀ := by
  ext i j
  simp only [shift,Matrix.star_apply,shift_entry,Matrix.transpose_apply,apply_ite star,sg_star,star_zero]

theorem form_link {X : Op (Cell L)} (hx : star X = Xᵀ) :
    form leg (Matter.link X) =
      -(∑ i, ∑ j, X i j • (segment i j * az j)) := by
  have ha (z : ℂ) : (Complex.I * z) * Complex.I = -z := by
    rw [mul_right_comm,Complex.I_mul_I,neg_one_mul]
  have hb (z : ℂ) : ((-Complex.I) * z) * (-Complex.I) = -z := by
    rw [neg_mul,neg_mul_neg,ha]
  simp only [form_eq,Matter.link,Fintype.sum_sum_type,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
    zero_smul,Finset.sum_const_zero,zero_add,add_zero,star_smul,hx,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,leg_AB,leg_BA,smul_smul,Complex.star_def,Complex.conj_I,ha,hb]
  simp only [neg_smul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm,← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

theorem form_one :
    form leg (Matter.link (1 : Op (Cell L))) = -(∑ i : Cell L, az i) := by
  rw [form_link (by simp)]
  simp [Matrix.one_apply,ite_smul]

theorem edge_joint (g : Gauge L) (i : Cell L) (a : Bool) :
    edge i a * sector g =
      sg (g (i,a)) • (segment i (i+step a) * az (i+step a)) * sector g := by
  have hc : Commute (loop i a) (az (i+step a)) := by
    simpa using (loop_path i a).dimer (i+step a)
  have he : edge i a = link i a * az (i+step a) := by
    rw [link,mul_assoc,(az_reflect _).sq,mul_one]
  have hs : loop i a * sector g = sg (g (i,a)) • sector g :=
    (loop_checks L).joint_left g (i,a)
  rw [he,← link_from_loop,mul_assoc (star (stem i)),
    ((loop_path _ _).comm (stem_path _)).eq,← mul_assoc,← segment,
    mul_assoc _ (loop i a),hc.eq,← mul_assoc,mul_assoc _ (loop i a),hs,
    Matrix.smul_mul,Matrix.mul_smul]

theorem form_shift (a : Bool) (g : Gauge L) :
    form leg (Matter.link (shift L a g)) * sector g = -(∑ i, edge i a) * sector g := by
  rw [form_link (shift_real a g)]
  simp only [shift,shift_entry,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,neg_mul,Finset.sum_mul,edge_joint]

end Paths
end Kitaev
