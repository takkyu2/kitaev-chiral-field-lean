module

public import Chiral.NodeOdd
public import Chiral.SpinRatio

/-!
# Graded and physical derivatives agree exactly for an extension by an orthogonal mode
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

variable {δ : Type} [Fintype δ] [DecidableEq δ]
variable {C U K W B R : Op δ}

def offBlock (U : Op δ) : Op (δ ⊕ δ) := fromBlocks 0 (star U) U 0

theorem same_extension (hu : U ∈ unitary (Op δ)) (hc : C ∈ unitary (Op δ))
    (h : Commute (star U * C) B) : extend hc B = extend hu B := by
  have he := congrArg (fun X => U*X*star C) h.eq
  have hv : dress C B = dress U B := by
    rw [← mul_assoc,← mul_assoc,hu.2,one_mul,mul_assoc _ B,mul_assoc,mul_assoc,mul_assoc (star U),hc.2,mul_one] at he
    simpa only [dress,mul_assoc] using he
  rw [extend_apply,extend_apply,hv]

theorem off_comm (hu : U ∈ unitary (Op δ)) (B : Op δ) :
    Commute (offBlock U) (extend hu B) := by
  have he : star U * dress U B = B*star U := by
    rw [dress,← mul_assoc,← mul_assoc,hu.1,one_mul]
  have hv : dress U B * U = U*B := by
    rw [dress,mul_assoc,hu.1,mul_one]
  simp [Commute,SemiconjBy,offBlock,extend_apply,fromBlocks_multiply,he,hv]

theorem off_double (hu : U ∈ unitary (Op δ)) (B R K W : Op δ) :
    mean (plus R) (Soft.grad (offBlock W) 1 (Soft.grad (offBlock K) 0 (extend hu B))) =
      mean R (star W*K*B-star W*dress U B*K+star K*dress U B*W-B*star K*W) := by
  simp only [Soft.grad_def,sign₂,one_ne_zero,ite_false,ite_true,neg_smul,one_smul,
    sub_neg_eq_add,offBlock,extend_apply,plus,mean,mul_sub,sub_mul,mul_add,
    fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,trace_add,trace_sub,mul_assoc]
  simp [trace,Fintype.sum_sum_type]
  abel

theorem bridge_pair (hu : U ∈ unitary (Op δ)) (hk : star (attach U K) = attach U K)
    (hw : star (attach U W) = attach U W) (B R : Op δ) :
    mean (plus R) (Soft.grad (offBlock W) 1 (Soft.grad (offBlock K) 0 (extend hu B))) =
      4*mean R (pairD (attach U K) (attach U W) B) := by
  have he {A : Op δ} (ha : star (attach U A) = attach U A) (V : Op δ) :
      attach U A * B * attach U V = star A * dress U B * V := by
    conv_lhs => lhs; lhs; rw [← ha]
    simp only [attach,star_smul,Complex.star_def,Complex.conj_I,star_mul,star_star,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
      dress,mul_assoc]
  rw [off_double hu,pairD,oddD,evenD,Matrix.mul_smul,Matrix.smul_mul,← smul_add,smul_smul,
    mean_smul,← mul_assoc,show (4:ℂ)*(2⁻¹*2⁻¹) = 1 by norm_num,one_mul,mul_sub,sub_mul,
    ← mul_assoc,attach_mul hu hw,← mul_assoc _ B,he hw,he hk,mul_assoc B (attach U K),attach_mul hu hk]
  congr 1
  rw [mul_assoc B]
  abel

end PlaneSpin
end Kitaev
