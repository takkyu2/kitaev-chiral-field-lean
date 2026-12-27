module

public import Chiral.Grade

/-!
# The complete second and third order matrices, including exchange
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

variable {R : Obs L}

theorem split_second (hl : Even L) (hr : ∀ s, Commute R (W s)) (J : ℝ) (h : Triple) :
    second (flat L) R (perturb L J h) (perturb L J h) =
      J^2 • second (flat L) R (wrong L) (wrong L) +
        ∑ a : Axis, (h a)^2 • second (flat L) R (component L a) (component L a) := by
  have hu (a : Kind) :
      (∑ b : Kind, (coeff J h a * coeff J h b) • second (flat L) R (vertex L b) (vertex L a)) =
        (coeff J h a)^2 • second (flat L) R (vertex L a) (vertex L a) := by
    rw [Finset.sum_eq_single a, pow_two]
    · intro b _ hb
      rw [second_select hl hr hb,smul_zero]
    simp
  rw [sum_kind]
  simp only [second,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [show ∀ a b : Obs L, flat L * a * R * b * flat L = second (flat L) R a b from
    fun _ _ => rfl,hu]
  simp only [Fintype.sum_option,coeff,vertex,neg_sq]

def joint (R : Obs L) (a : Axis) :=
  cubic (flat L) R (wrong L) (component L a) (component L a) +
  cubic (flat L) R (component L a) (wrong L) (component L a) +
  cubic (flat L) R (component L a) (component L a) (wrong L)

def six (f : Axis → Axis → Axis → Obs L) :=
  ∑ a, ∑ b, ∑ c, if distinct a b c then f a b c else 0

def tri (R : Obs L) :=
  six fun a b c => cubic (flat L) R (component L a) (component L b) (component L c)

theorem axes_product (h : Triple) {a b c : Axis} (hd : distinct a b c) :
    h a * h b * h c = product h := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [distinct] at hd <;> unfold product <;> ring!

omit [NeZero L] in
theorem sum_allowed (f : Kind → Kind → Kind → Obs L) :
    (∑ a, ∑ b, ∑ c, if allowed a b c then f a b c else 0) =
    (∑ a : Axis, (f none a a + f a none a + f a a none)) +
    six (fun a b c => f a b c) := by
  simp only [six,Fintype.sum_option,allowed,Bool.false_eq_true,ite_false,
    beq_iff_eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_add_distrib,
    Finset.sum_const_zero,zero_add]
  abel

theorem split_cubic (hl : Even L) (hr : ∀ s, Commute R (W s)) (J : ℝ) (h : Triple) :
    cubic (flat L) R (perturb L J h) (perturb L J h) (perturb L J h) =
      J • (∑ a : Axis, (h a)^2 • joint R a) - product h • tri R := by
  let f := fun a b c => (coeff J h a * coeff J h b * coeff J h c) •
    cubic (flat L) R (vertex L a) (vertex L b) (vertex L c)
  have ht (a b c) : f a b c = if allowed a b c then f a b c else 0 := by
    split
    · rfl
    next h₁ => simp only [f,cubic_select hl hr (Bool.eq_false_iff.mpr h₁),smul_zero]
  have hv : cubic (flat L) R (perturb L J h) (perturb L J h) (perturb L J h) =
      ∑ a, ∑ b, ∑ c, f a b c := by
    rw [sum_kind]
    simp only [cubic,f,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    module
  rw [hv]
  have hu : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ b, ∑ c, if allowed a b c then f a b c else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ht a b c
  rw [hu,sum_allowed,sub_eq_add_neg]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [f,vertex,coeff,joint,smul_add,smul_smul]
    module
  · simp only [tri,six,Finset.smul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split
    next he =>
      simp only [f,coeff,vertex,neg_mul,neg_neg,mul_neg,axes_product h he,neg_smul]
    simp

end Coupled
end Kitaev
