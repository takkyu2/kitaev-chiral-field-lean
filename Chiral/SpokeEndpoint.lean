module

public import Chiral.SpokeAngles

/-!
# Exact anticommutators at a physical endpoint, including the nodal remainder
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

theorem real_endpoint (hu : Legs U) (hf : Silent i f) (a : Axis) (b : Bool) :
    star (localLeg U f i a b 0) = localLeg U f i a b 0 := by
  cases b
  · rw [(at_origin U f i a).1]
    exact spoke_herm hu hf.2.2.1
  rw [(at_origin U f i a).2,star_smul,show star (signAt i) = signAt i by
    simpa only [spinSign,ite_true] using spinSign_star i true]
  exact congrArg (signAt i • ·) (spoke_herm hu (hf.2.2.2 a))

theorem mode_endpoint (hu : Legs U) (hf : Silent i f) (a : Axis) (b c : Bool)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    anti (star (spinMode U f i a b k)) (localLeg U f i a c 0) =
      if b = c then (L:ℂ)⁻¹ • (2:Op d) else 0 := by
  have ht := congrArg star (mode_star hu hf a b hk)
  rw [star_star] at ht
  rw [anti]
  conv_lhs =>
    rhs
    rw [← ht]
    lhs
    rw [← real_endpoint hu hf]
  simp only [spinMode,transform,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,coeff_neg,← Finset.sum_add_distrib,← smul_add,leg_car hu hf]
  by_cases h : b = c
  · simp [h,coeff,wave]
  simp [h]

def endpoint (U : Site L → Op d) (f : Site L → ℝ) (i : Site L) (a : Axis)
    (s : Bool) : Op d := if s then arrow U f i * linkAt U i a else arrow U f i

theorem endpoint_true (hu : Legs U) (hf : Silent i f) (a : Axis) :
    endpoint U f i a true = (-Complex.I) • localLeg U f i a true 0 := by
  rw [endpoint,ite_eq_left rfl,(at_origin U f i a).2,hf.link hu,Matrix.mul_smul,← mul_assoc,
    show arrow U f i * arrow U f i = 1 from (spoke_reflect hu hf.2.1 hf.2.2.1).sq,
    one_mul,smul_smul]

theorem create_endpoint (hu : Legs U) (hf : Silent i f) (a : Axis) (s : Bool)
    {k : Cell L} (hk : amplitude k ≠ 0) :
    anti (star (create U f i a k)) (endpoint U f i a s) =
      ((L:ℂ)⁻¹ * (if s then weightV k else 1)) • (1:Op d) := by
  rw [create,ite_eq_right hk,polarLeg,star_smul,star_inv₀,star_ofNat,star_sub,star_smul,
    anti_scale,anti_sub,anti_scale]
  have htwo : (2:Op d) = (2:ℂ) • (1:Op d) := by rw [two_smul,one_add_one_eq_two]
  cases s
  · rw [show endpoint U f i a false = localLeg U f i a false 0 from (at_origin U f i a).1.symm,
      mode_endpoint hu hf _ _ _ hk,mode_endpoint hu hf _ _ _ hk]
    simp only [ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,smul_zero,sub_zero,
      htwo,smul_smul]
    congr 1
    ring
  rw [endpoint_true hu hf,anti_scale',anti_scale',mode_endpoint hu hf _ _ _ hk,
    mode_endpoint hu hf _ _ _ hk]
  simp only [ite_true,Bool.false_eq_true,ite_false,smul_zero,zero_sub,htwo,smul_smul,
    ← neg_smul,star_mul,show star Complex.I = -Complex.I by simp,weightV]
  congr 1
  linear_combination -((L:ℂ)⁻¹ * star (unitPhase k)) * Complex.I_mul_I

end Defect.Spokes
end Kitaev
