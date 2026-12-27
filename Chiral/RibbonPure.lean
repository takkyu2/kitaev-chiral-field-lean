module

public import Chiral.RibbonState
public import Chiral.PhysicalCompare

/-!
# Normalized kets in arbitrary rank-one spin projections
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {a b v w : Ket d} {P Q A B X Y : Op d} {ε δ : ℝ}
variable {u t : Ket d} {z : ℂ}

theorem act_pure (v w : Ket d) : act (pure v) w = inner ℂ v w • v :=
  WithLp.ofLp_injective 2 (pure_action v w)

theorem self_pure (hv : ‖v‖ = 1) : act (pure v) v = v := by
  rw [act_pure,inner_self_eq_norm_sq_to_K,hv]
  simp

omit [DecidableEq d] in
theorem pure_nonzero (hv : ‖v‖ = 1) : pure v ≠ 0 := by
  intro h
  have ht := (pure_state v hv).2
  simp [h] at ht

theorem ray (hp : IsStarProjection P) (hr : P.rank = 1) :
    ∃ v : Ket d, ‖v‖ = 1 ∧ pure v = P := by
  have hn := (Swap.pure_state hp hr).2
  have hh : P.IsHermitian := hp.isSelfAdjoint
  obtain ⟨i,hi⟩ : ∃ i, hh.eigenvalues i ≠ 0 := by
    by_contra! h
    rw [hh.trace_eq_sum_eigenvalues] at hn
    simp [h] at hn
  let v := hh.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hh.eigenvectorBasis.orthonormal.1 i
  have he : P * pure v = (hh.eigenvalues i : ℂ) • pure v := by
    unfold pure v
    rw [mul_vecMulVec,hh.mulVec_eigenvectorBasis]
    ext j k
    simp [vecMulVec,Complex.real_smul,mul_assoc]
  have hu : P * pure v = pure v := by
    have hj := congrArg (P * ·) he
    rw [← mul_assoc,hp.isIdempotentElem.eq,Matrix.mul_smul] at hj
    apply smul_right_injective (Op d) (Complex.ofReal_ne_zero.mpr hi)
    exact hj.symm.trans he
  have ha : pure v * P = pure v := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,show star (pure v) = pure v from
      pure_hermitian v] using congrArg star hu
  have hb := Swap.pure_compress hp hr (pure v)
  rw [hu,ha,mean,hu,(pure_state v hv).2,one_smul] at hb
  exact ⟨v,hv,hb⟩

theorem inner_zero (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : pure v * pure w = 0) :
    inner ℂ v w = 0 := by
  have he := congrArg (fun M : Op d => act M w) h
  simp only [act_mul,self_pure hw,act_pure,act,map_zero,_root_.zero_apply] at he
  exact (smul_eq_zero.mp he).resolve_right (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))

end Ribbon
end Kitaev
