module

public import Chiral.PureChern

/-!
# A projector covariance forces the exact vacuum equation for the spin strings
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Effective
open Filter Majorana Swap Paths FluxBound Matter Bloch Soft
open scoped MatrixOrder

open Topology
set_option synthInstance.maxSize 1024
variable {L : ℕ} [NeZero L] {g k : Gauge L} {x y κ : ℝ} {P U R : Obs L}
variable {D F : Frame (Space L)} {i j : Pin L} {p q : Cell L}

theorem cov_complement (hu : U ∈ unitary (Obs L)) (hr : State R) :
    (covariance U R)ᵀ = 1 - covariance U R := by
  ext i j
  have he := congrArg (mean R) ((carried_legs hu).car i j)
  rw [mean_add] at he
  rw [transpose_apply,Matrix.sub_apply,Matrix.one_apply,covariance,Matrix.of_apply,Matrix.of_apply]
  split
  next h =>
    rw [ite_eq_left h,← one_add_one_eq_two,mean_add,mean_one hr] at he
    linear_combination (norm := ring) (2:ℂ)⁻¹ * he
  next h =>
    rw [ite_eq_right h,show mean R 0 = 0 by simp [mean]] at he
    linear_combination (norm := ring) (2:ℂ)⁻¹ * he

theorem count_mean (A : Op (Pin L)) :
    mean R (form (carried U) A) = trace (A * covariance U R) := by
  simp only [form_eq,mean_smul,mean_sum,trace,diag_apply,Matrix.mul_apply,covariance,
    Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem count_vacuum (hr : IsStarProjection R) (hn : R.rank = 1)
    (hp : IsStarProjection (covariance U R)) :
    form (carried U) (1 - covariance U R) * R = 0 := by
  let X := form (carried U) (1 - covariance U R)
  have hm : mean R X = 0 := by
    unfold X
    rw [count_mean,sub_mul,one_mul,hp.isIdempotentElem.eq,sub_self,trace_zero]
  have hh : R * X * R = 0 := by rw [Swap.pure_compress hr hn,hm,zero_smul]
  have hpos : 0 ≤ X := form_nonneg _ hp.one_sub.nonneg
  obtain ⟨W,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos
  have hk : W * R = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,show star R = R from hr.isSelfAdjoint,← mul_assoc,mul_assoc R,← hw,hh]
  change X * R = _
  rw [hw,mul_assoc,hk,mul_zero]

theorem sample_proj (hx : Near x) (hy : Near y) (hk : κ ≠ 0)
    {t : Bool → ℂ} (ht : ∀ c, ‖t c‖ = 1) :
    IsStarProjection (bundle (waveBasis L t) (samples L t (occupied x y κ))) := by
  have hu := wave_unit (L := L) ht
  constructor
  · rw [IsIdempotentElem,← bundle_mul hu]
    congr 1
    funext k
    apply occupied_sq
    exact delta_pos hx hy hk (by simp [ht]) (by simp [ht])
  rw [IsSelfAdjoint,← bundle_star]
  congr 1
  funext k
  exact occupied_star _ _ _ _ _

end Effective
end Kitaev
