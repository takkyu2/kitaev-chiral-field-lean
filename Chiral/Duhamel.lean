module

public import Chiral.SpinFilter

/-!
# Unitary conjugation and an exact integral remainder
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open NormedSpace MeasureTheory
variable {d : Type} [Fintype d] [DecidableEq d] {U : Op d}

/-- Evolution from a skew-adjoint generator. -/
def flow (U : Op d) (t : ℝ) (X : Op d) := exp (t • (-U)) * X * exp (t • U)

theorem exp_unit (hu : star U = -U) (t : ℝ) : exp (t • U) ∈ unitary (Op d) := by
  have ht : star (exp (t • U)) = exp (-(t • U)) := by
    rw [star_exp,star_smul,star_trivial t,hu,smul_neg]
  constructor
  · rw [ht,← Matrix.exp_add_of_commute _ _ (Commute.refl (t • U)).neg_left,neg_add_cancel,exp_zero]
  rw [ht,← Matrix.exp_add_of_commute _ _ (Commute.refl (t • U)).neg_right,add_neg_cancel,exp_zero]

theorem flow_dress (hu : star U = -U) (t : ℝ) (X : Op d) :
    flow U t X = dress (star (exp (t • U))) X := by
  rw [flow,dress,star_star,star_exp,star_smul,star_trivial t,hu]

theorem flow_norm (hu : star U = -U) (t : ℝ) (X : Op d) : ‖flow U t X‖ = ‖X‖ := by
  rw [flow_dress hu,norm_dress (star_unit (exp_unit hu _))]

theorem flow_zero (U X : Op d) : flow U 0 X = X := by
  rw [flow,zero_smul,zero_smul,exp_zero,one_mul,mul_one]

theorem flow_add (U X Y : Op d) (t : ℝ) : flow U t (X+Y) = flow U t X + flow U t Y := by
  rw [flow,mul_add,add_mul]
  rfl

theorem flow_deriv (U X : Op d) (t : ℝ) :
    HasDerivAt (fun s => flow U s X) (flow U t (bracket X U)) t := by
  have he := ((hasDerivAt_exp_smul_const (-U) t).mul_const X).mul
    (hasDerivAt_exp_smul_const' U t)
  convert he using 1
  · rfl
  simp only [flow,bracket]
  noncomm_ring

theorem flow_cont (U X : Op d) : Continuous fun t => flow U t X :=
  continuous_iff_continuousAt.mpr fun t => (flow_deriv U X t).continuousAt

def kernel (n : ℕ) (t : ℝ) := (1-t)^n / n.factorial

theorem kernel_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (kernel (n+1)) (-(kernel n t)) t := by
  have he := (((hasDerivAt_id' t).const_sub 1).pow (n+1)).div_const ((n+1).factorial:ℝ)
  convert he using 1
  · rfl
  simp only [kernel,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem kernel_cont (n : ℕ) : Continuous (kernel n) := by unfold kernel; fun_prop

def weighted (U X : Op d) (n : ℕ) (t : ℝ) := kernel n t • flow U t X

theorem weighted_cont (U X : Op d) (n : ℕ) : Continuous (weighted U X n) :=
  (kernel_cont n).smul (flow_cont U X)

theorem weighted_deriv (U X : Op d) (n : ℕ) (t : ℝ) :
    HasDerivAt (weighted U X (n+1)) (weighted U (bracket X U) (n+1) t - weighted U X n t) t := by
  have he := (kernel_deriv n t).smul (flow_deriv U X t)
  rw [neg_smul,← sub_eq_add_neg] at he
  exact he

def tail (U X : Op d) (n : ℕ) := ∫ t in (0:ℝ)..1, weighted U X n t

theorem duhamel (U X : Op d) : flow U 1 X = X + tail U (bracket X U) 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => flow_deriv U X t) ((flow_cont U _).intervalIntegrable 0 1)
  simp only [tail,weighted,kernel,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rw [he,flow_zero,add_sub_cancel]

theorem tail_step (U X : Op d) (n : ℕ) :
    tail U X n = (1/((n+1).factorial:ℝ)) • X + tail U (bracket X U) (n+1) := by
  have hf := (weighted_cont U (bracket X U) (n+1)).intervalIntegrable (μ := volume) 0 1
  have hg := (weighted_cont U X n).intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => weighted_deriv U X n t) (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg] at he
  change tail U _ _ - tail U X n = _ at he
  have h₁ : weighted U X (n+1) 1 = 0 := by simp [weighted,kernel]
  have h₀ : weighted U X (n+1) 0 = (1/((n+1).factorial:ℝ)) • X := by
    simp [weighted,kernel,flow_zero]
  rw [h₁,h₀] at he
  rw [sub_eq_sub_iff_add_eq_add,zero_add] at he
  rw [← he,add_comm]

end Frequency
end Kitaev
