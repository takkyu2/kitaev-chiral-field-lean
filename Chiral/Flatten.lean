module

public import Chiral.Count
public import Chiral.Generator

/-!
# The energy lower bound and spectral flattening of a Majorana matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open FluxBound Matter
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {U : n → Op d} {A B : Op n}

def floorEnergy (A : Op n) := -tr (magnitude A) / 2

theorem mag_nonneg (A : Op n) : 0 ≤ magnitude A := CFC.sqrt_nonneg _

theorem mag_sq (ha : star A = A) : magnitude A * magnitude A = A * A := by
  change CFC.abs A * CFC.abs A = _
  rw [CFC.abs_mul_abs,ha]

theorem mag_comm (ha : star A = A) : Commute (magnitude A) A :=
  CFC.commute_abs_self _ (IsSelfAdjoint.isStarNormal ha)

theorem mag_real (ha : star A = A) (ht : Aᵀ = -A) :
    (magnitude A)ᵀ = magnitude A := by
  symm
  apply CFC.sqrt_unique
  · rw [← transpose_mul,mag_sq ha,transpose_mul,ht,neg_mul_neg,ha]
  exact (Matrix.nonneg_iff_posSemidef.mp (mag_nonneg _)).transpose.nonneg

theorem Legs.real_sym (h : Legs U) (ha : star A = A) (ht : Aᵀ = A) :
    form U A = (tr A / 2) • (1:Op d) := by
  have hr : (tr A : ℂ) = trace A := by
    apply Complex.conj_eq_iff_re.mp
    change star (trace A) = _
    rw [← trace_conjTranspose,← star_eq_conjTranspose,ha]
  rw [h.sym ht,smul_smul,← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_ofNat,hr,
    div_eq_mul_inv,mul_comm]

theorem Legs.excess (hu : Legs U) (ha : star A = A) (ht : Aᵀ = -A) :
    form U A - floorEnergy A • (1:Op d) = form U (magnitude A + A) := by
  have hh : star (magnitude A) = magnitude A := (mag_nonneg A).isSelfAdjoint
  rw [map_add,hu.real_sym hh (mag_real ha ht),floorEnergy,neg_div,neg_smul,
    sub_neg_eq_add,add_comm]

theorem Legs.vacuum_bound (hu : Legs U) (ha : star A = A) (ht : Aᵀ = -A) :
    floorEnergy A • (1:Op d) ≤ form U A := by
  rw [← sub_nonneg,hu.excess ha ht]
  apply form_nonneg
  change 0 ≤ CFC.abs A + A
  rw [CFC.abs_add_self A ha,two_smul]
  exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)

def flatSign (A : Op n) := A * (magnitude A)⁻¹
def occupation (A : Op n) := (2:ℝ)⁻¹ • (1 + flatSign A)

theorem mag_unit (ha : star A = A) (h : IsUnit A) : IsUnit (magnitude A) :=
  isUnit_of_mul_isUnit_left ((mag_sq ha).symm ▸ h.mul h : IsUnit (magnitude A * magnitude A))

theorem inv_commute (h : Commute B A) (hi : IsUnit B) : Commute B⁻¹ A := by
  have hh := (isUnit_iff_isUnit_det _).mp hi
  have he := congrArg (fun M => B⁻¹ * M * B⁻¹) h.eq
  change B⁻¹ * A = A * B⁻¹
  rw [← mul_assoc,nonsing_inv_mul _ hh,one_mul,← mul_assoc B⁻¹,mul_assoc _ B,mul_nonsing_inv _ hh,
    mul_one] at he
  exact he.symm

theorem flatSign_star (ha : star A = A) (hi : IsUnit A) :
    star (flatSign A) = flatSign A := by
  have hs : (magnitude A)ᴴ = magnitude A := (mag_nonneg A).isSelfAdjoint
  rw [flatSign,star_mul,ha,star_eq_conjTranspose,conjTranspose_nonsing_inv,hs]
  exact inv_commute (mag_comm ha) (mag_unit ha hi)

theorem flatSign_skew (ha : star A = A) (ht : Aᵀ = -A) (hi : IsUnit A) :
    (flatSign A)ᵀ = -flatSign A := by
  rw [flatSign,transpose_mul,transpose_nonsing_inv,mag_real ha ht,ht,mul_neg,
    (inv_commute (mag_comm ha) (mag_unit ha hi)).eq]

theorem flatSign_mul (ha : star A = A) (hi : IsUnit A) :
    flatSign A * magnitude A = A := by
  rw [flatSign,mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (mag_unit ha hi)),
    mul_one]

theorem mul_flatSign (ha : star A = A) (hi : IsUnit A) :
    magnitude A * flatSign A = A := by
  rw [flatSign,← mul_assoc,(mag_comm ha).eq,mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (mag_unit ha hi)),mul_one]

theorem flatSign_sq (ha : star A = A) (hi : IsUnit A) : flatSign A * flatSign A = 1 := by
  have hd := (isUnit_iff_isUnit_det _).mp (mag_unit ha hi)
  have hh : flatSign A * A = magnitude A := by
    rw [flatSign,mul_assoc,(inv_commute (mag_comm ha) (mag_unit ha hi)).eq,← mul_assoc,
      ← mag_sq ha,mul_assoc,mul_nonsing_inv _ hd,mul_one]
  conv_lhs => arg 2; rw [flatSign]
  rw [← mul_assoc,hh,mul_nonsing_inv _ hd]

theorem occupation_polar (ha : star A = A) (ht : Aᵀ = -A) (hi : IsUnit A) :
    Polar (occupation A) := by
  constructor
  · constructor
    · change _ * _ = _
      rw [occupation,Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,one_mul,mul_add,
        mul_one,flatSign_sq ha hi,add_comm (flatSign A),← two_smul ℝ,smul_smul]
      norm_num
    · change star _ = _
      rw [occupation,star_smul,star_trivial,star_add,star_one,flatSign_star ha hi]
  · rw [eq_sub_iff_add_eq,occupation,Matrix.transpose_smul,transpose_add,transpose_one,
      flatSign_skew ha ht hi,← smul_add,show (1 + -flatSign A) + (1 + flatSign A) =
        1 + 1 from by abel,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

theorem fill_product (ha : star A = A) (hi : IsUnit A) :
    (2:ℝ) • (magnitude A * occupation A) = magnitude A + A := by
  rw [occupation,Matrix.mul_smul,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
    mul_add,mul_one,mul_flatSign ha hi]

theorem fill_comm (ha : star A = A) (hi : IsUnit A) :
    Commute (magnitude A) (occupation A) := by
  have hc : Commute (magnitude A) (flatSign A) :=
    (mul_flatSign ha hi).trans (flatSign_mul ha hi).symm
  exact ((Commute.one_right _).add_right hc).smul_right _

theorem Legs.excess_lower (hu : Legs U) (ha : star A = A) (ht : Aᵀ = -A) (hi : IsUnit A)
    {m : ℝ} (hm : m • (1:Op n) ≤ magnitude A) :
    (2*m) • form U (occupation A) ≤ form U A - floorEnergy A • (1:Op d) := by
  have hp := (occupation_polar ha ht hi).proj.nonneg
  have hc := (fill_comm ha hi).sub_left ((Commute.one_left (occupation A)).smul_left m)
  have he := hc.mul_nonneg (sub_nonneg.mpr hm) hp
  rw [sub_mul,Matrix.smul_mul,one_mul,sub_nonneg] at he
  rw [hu.excess ha ht,← fill_product ha hi,form_real,mul_smul]
  exact smul_le_smul_of_nonneg_left (by rw [← form_real]; exact form_mono _ he) (by norm_num)

theorem Legs.excess_upper (hu : Legs U) (ha : star A = A) (ht : Aᵀ = -A) (hi : IsUnit A)
    {m : ℝ} (hm : magnitude A ≤ m • (1:Op n)) :
    form U A - floorEnergy A • (1:Op d) ≤ (2*m) • form U (occupation A) := by
  have hp := (occupation_polar ha ht hi).proj.nonneg
  have hc := ((Commute.one_left (occupation A)).smul_left m).sub_left (fill_comm ha hi)
  have he := hc.mul_nonneg (sub_nonneg.mpr hm) hp
  rw [sub_mul,Matrix.smul_mul,one_mul,sub_nonneg] at he
  rw [hu.excess ha ht,← fill_product ha hi,form_real,mul_smul]
  exact smul_le_smul_of_nonneg_left (by rw [← form_real]; exact form_mono _ he) (by norm_num)

theorem occupation_start (ha : star A = A) (he : A * A = 1) :
    occupation A = (2:ℝ)⁻¹ • (1 + A) := by
  simp [occupation,flatSign,magnitude,ha,he]

theorem occupation_cont {X : Type} [TopologicalSpace X] {f : X → Op n} {s : Set X}
    (hc : ContinuousOn f s) (hi : ∀ x ∈ s, IsUnit (magnitude (f x))) :
    ContinuousOn (fun x => occupation (f x)) s := by
  have hm : ContinuousOn (fun x => magnitude (f x)) s :=
    CFC.continuousOn_sqrt.comp (hc.star.mul hc) fun x _ => star_mul_self_nonneg (f x)
  have hv : ContinuousOn (fun x => (magnitude (f x))⁻¹) s := by
    intro x hx
    simp only [nonsing_inv_eq_ringInverse]
    have ha : AnalyticAt ℂ (Ring.inverse : Op n → Op n) (magnitude (f x)) :=
      analyticAt_inverse (hi x hx).unit
    exact Filter.Tendsto.comp ha.continuousAt (hm x hx)
  exact (continuousOn_const (c := (2:ℝ)⁻¹)).smul ((continuousOn_const (c := (1:Op n))).add (hc.mul hv))

end Majorana
end Kitaev
