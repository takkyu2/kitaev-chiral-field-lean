module

public import Chiral.Clifford
public import Chiral.PhaseAverage

/-!
# A unitary exchange between two Clifford families
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Swap
open NormedSpace

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

structure Pair (C D : n → Op d) : Prop where
  left : ∀ i, Reflection (C i)
  right : ∀ i, Reflection (D i)
  first : ∀ i j, i ≠ j → C i * C j = -(C j * C i)
  second : ∀ i j, i ≠ j → D i * D j = -(D j * D i)
  cross : ∀ i j, C i * D j = -(D j * C i)

def rotor (C D : n → Op d) := (2:ℝ)⁻¹ • ∑ i, C i * D i
def flow (T : Op d) (t : ℝ) := exp (t • T)

variable {C D : n → Op d} {T A B : Op d}

omit [Fintype n] [DecidableEq n] in
theorem Pair.swap (h : Pair C D) : Pair D C :=
  ⟨h.right,h.left,h.second,h.first,fun i j => by rw [h.cross,neg_neg]⟩

omit [DecidableEq n] in
theorem Pair.rotor_swap (h : Pair C D) : rotor D C = -rotor C D := by
  simp only [rotor,fun i => h.swap.cross i i,Finset.sum_neg_distrib,smul_neg]

omit [DecidableEq n] in
theorem Pair.skew (h : Pair C D) : star (rotor C D) = -rotor C D := by
  conv_rhs => rw [← h.rotor_swap]
  simp only [rotor,star_smul,star_trivial ((2:ℝ)⁻¹),star_sum,star_mul,
    fun i => (h.left i).herm.star_eq,fun i => (h.right i).herm.star_eq]

omit [Fintype n] in
theorem Pair.single (h : Pair C D) (i j : n) :
    C i * D i * C j - C j * (C i * D i) =
      if i = j then -((2:ℝ) • D i) else 0 := by
  rw [mul_assoc,h.swap.cross,mul_neg,← mul_assoc]
  split
  next he =>
    subst j
    rw [(h.left i).sq,← mul_assoc,(h.left i).sq,one_mul,two_smul]
    abel
  next he =>
    rw [h.first i j he,neg_mul,neg_neg,mul_assoc,sub_self]

omit [DecidableEq n] in
theorem Pair.left_rule (h : Pair C D) (i : n) :
    rotor C D * C i - C i * rotor C D = -D i := by
  classical
  simp only [rotor,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib,h.single,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    smul_neg,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [DecidableEq n] in
theorem Pair.right_rule (h : Pair C D) (i : n) :
    rotor C D * D i - D i * rotor C D = C i := by
  have hh := h.swap.left_rule i
  rwa [h.rotor_swap,neg_mul,mul_neg,← neg_sub',neg_inj] at hh

theorem flow_zero (T : Op d) : flow T 0 = 1 := by simp [flow]

theorem flow_star (h : star T = -T) (t : ℝ) : star (flow T t) = flow T (-t) := by
  rw [flow,star_exp,star_smul,star_trivial t,h,flow,neg_smul,smul_neg]

theorem flow_unit (h : star T = -T) (t : ℝ) : flow T t ∈ unitary (Op d) := by
  have he : star (flow T t) * flow T t = 1 := by
    rw [flow_star h,flow,flow,neg_smul,← Matrix.exp_add_of_commute _ _
      (Commute.refl (t • T)).neg_left,neg_add_cancel,exp_zero]
  exact ⟨he,mul_eq_one_comm.mp he⟩

theorem flow_deriv (h : star T = -T) (A : Op d) (t : ℝ) :
    HasDerivAt (fun u => dress (flow T u) A)
      (T * dress (flow T t) A - dress (flow T t) A * T) t := by
  have he := ((hasDerivAt_exp_smul_const' T t).mul_const A).mul
    (hasDerivAt_exp_smul_const' T t).star
  convert he using 1 <;> try rfl
  simp only [dress,flow,star_mul,h,sub_eq_add_neg,mul_neg,mul_assoc]

/-- Solve the two generator identities by differentiating in the rotating frame. -/
theorem flow_plane (h : star T = -T) (ha : T * A - A * T = -B) (hb : T * B - B * T = A)
    (t : ℝ) : dress (star (flow T t)) A = Real.cos t • A + Real.sin t • B := by
  let R (s : ℝ) := Real.cos s • A + Real.sin s • B
  have hd (s : ℝ) : HasDerivAt R (R s * T - T * R s) s := by
    have he := ((Real.hasDerivAt_cos s).smul (hasDerivAt_const s A)).add
      ((Real.hasDerivAt_sin s).smul (hasDerivAt_const s B))
    convert he using 1
    simp only [R,smul_zero,zero_add,add_mul,mul_add,
      Matrix.smul_mul,Matrix.mul_smul]
    rw [add_sub_add_comm,← smul_sub,← smul_sub,← neg_sub (T*A),ha,← neg_sub (T*B),hb,
      neg_neg,smul_neg,neg_smul,add_comm]
  let f (s : ℝ) := dress (flow T s) (R s)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hu := hasDerivAt_exp_smul_const T s
    have he := ((hu.mul (hd s)).mul hu.star)
    convert he using 1 <;> try rfl
    simp only [Pi.mul_apply,star_mul,h]
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have hg : f 0 = A := by simp [f,dress,flow_zero,R]
  rw [hg] at hc
  exact (congrArg (dress (star (flow T t))) hc.symm).trans (dress_cancel' (flow_unit h t) _)

omit [DecidableEq n] in
theorem Pair.flow_C (h : Pair C D) (i : n) (t : ℝ) :
    dress (star (flow (rotor C D) t)) (C i) = Real.cos t • C i + Real.sin t • D i :=
  flow_plane h.skew (h.left_rule i) (h.right_rule i) t

omit [DecidableEq n] in
theorem Pair.flow_D (h : Pair C D) (i : n) (t : ℝ) :
    dress (star (flow (rotor C D) t)) (D i) = Real.cos t • D i - Real.sin t • C i := by
  have ha : rotor C D * D i - D i * rotor C D = -(-C i) := by rw [h.right_rule,neg_neg]
  have hb : rotor C D * (-C i) - (-C i) * rotor C D = D i := by
    rw [mul_neg,neg_mul,← neg_sub',h.left_rule,neg_neg]
  rw [flow_plane h.skew ha hb,smul_neg,sub_eq_add_neg]

end Swap
end Kitaev
