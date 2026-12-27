module

public import Chiral.VacuumExchange
public import Chiral.RowJet

/-!
# Quarter-turn intertwining of all energy moments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {A B G E : Op n} {C D : n → Op d} {i : n} {a t u w : ℝ}

def quarter (C D : n → Op d) := star (flow (rotor C D) (Real.pi/2))

omit [DecidableEq n] in
theorem quarter_unit (h : Pair C D) : quarter C D ∈ unitary (Op d) :=
  (star (⟨_,flow_unit h.skew (Real.pi/2)⟩ : unitary (Op d))).property

omit [DecidableEq n] in
theorem quarter_shift (h : Pair C D) (i : n) :
    C i * quarter C D = -(quarter C D * D i) := by
  let W := flow (rotor C D) (Real.pi/2)
  have hu := h.flow_D i (Real.pi/2)
  rw [Real.sin_pi_div_two,Real.cos_pi_div_two,zero_smul,one_smul,zero_sub,dress,star_star] at hu
  have hh : star W * D i * W = -C i := hu
  have hv := congrArg (· * star W) hh
  rw [mul_assoc,show W * star W = 1 from (flow_unit h.skew _).2,mul_one,neg_mul] at hv
  change _ = -(star W * D i)
  rw [hv,neg_neg]
  rfl

omit [DecidableEq n] in
theorem quarter_form (h : Pair C D) (G : Op n) :
    form C G * quarter C D = quarter C D * form D G := by
  have he (i j : n) : star (C i)*C j*quarter C D = quarter C D * (star (D i)*D j) := by
    rw [(h.left i).herm.star_eq,(h.right i).herm.star_eq,mul_assoc,quarter_shift h,mul_neg,
      ← mul_assoc,quarter_shift h,neg_mul,neg_neg,mul_assoc]
  simp only [form_eq,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,he]

omit [DecidableEq n] in
theorem quarter_powers (h : Pair C D) (G : Op n) (t : ℝ) (m : ℕ) :
    raised C G t ^ m * quarter C D = quarter C D * raised D G t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : raised C G t * quarter C D = quarter C D * raised D G t := by
      rw [raised,raised,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,quarter_form h]
    rw [pow_succ,pow_succ,mul_assoc,hv,← mul_assoc,ih,mul_assoc]

omit [DecidableEq n] in
theorem quarter_moments {R : Op d} {m : ℕ} (h : Pair C D)
    (hr : Moments (raised D G t) R m a w) :
    Moments (raised C G t) (quarter C D * R) m a w := by
  intro j hj
  rw [← mul_assoc,quarter_powers h,mul_assoc]
  exact (CStarRing.norm_coe_unitary_mul ⟨_,quarter_unit h⟩ _).le.trans (hr _ hj)

end Shell
end Kitaev
