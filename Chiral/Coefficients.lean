module

public import Chiral.Remove

/-!
# The two compressed coefficients and all intermediate energies
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open Paths Bloch Patch FluxBound Matter Coupled
open scoped MatrixOrder

section Matrix
variable {d : Type} [Fintype d] [DecidableEq d]
variable {A U V X Y P : Op d} {B : Frame d} {s t : ℝ}

def y₂ (V D U : Op d) := (1/2:ℝ) • bracket (V+D) U

def y₃ (V D U : Op d) := (1/6:ℝ) • bracket (bracket (V+V+D) U) U

variable {R T D : Op d}

omit [DecidableEq d] in
theorem twice (hd : D * P = 0) (hd' : P * D = 0)
    (hu : U * P = -(R*V*P)) (hu' : P * U = P*V*R) :
    P * y₂ V D U * P = -second P R V V := by
  rw [y₂,Matrix.mul_smul,Matrix.smul_mul,bracket,mul_sub,sub_mul,← mul_assoc P (V+D),
    mul_add P _ D,hd',add_zero,mul_assoc _ U,hu,← mul_assoc P U,hu',mul_assoc _ (V+D),
    add_mul,hd,add_zero,mul_neg,← mul_assoc,← mul_assoc,← mul_assoc]
  unfold second
  module

theorem triple_bracket (ht : T*P = 0) (ht' : P*T = 0)
    (he : D = V + bracket T U) (hd : D*P = 0) (hd' : P*D = 0) :
    P * bracket (bracket (V+V+D) U) U * P = -(6 * (P*U*V*U*P)) := by
  have hv : V * P = -(T*U*P) := by
    rw [he,bracket,add_mul,sub_mul,mul_assoc U T P,ht,mul_zero,sub_zero] at hd
    exact eq_neg_of_add_eq_zero_left hd
  have hv' : P * V = P*U*T := by
    rw [he,bracket,mul_add,mul_sub,← mul_assoc P T,ht',zero_mul,zero_sub,← mul_assoc,
      ← sub_eq_add_neg,sub_eq_zero] at hd'
    exact hd'
  calc
    _ = (P*D)*U*U*P + P*U*U*(D*P) +
        2*((P*V)*U*U*P + P*U*U*(V*P) - P*U*D*U*P - P*U*(V+V)*U*P) := by
          unfold bracket
          noncomm_ring
    _ = _ := by rw [hd',hd,hv,hv',he,bracket]; noncomm_ring

theorem thrice (ht : T*P = 0) (ht' : P*T = 0) (he : D = V + bracket T U)
    (hd : D * P = 0) (hd' : P * D = 0)
    (hu : U * P = -(R*V*P)) (hu' : P * U = P*V*R) :
    P * y₃ V D U * P = cubic P R V V V := by
  rw [y₃,Matrix.mul_smul,Matrix.smul_mul,triple_bracket ht ht' he hd hd',
    mul_assoc _ U P,hu,hu',mul_neg,mul_neg,neg_neg,
    show (6:Op d) = ((6:ℕ):Op d) by norm_num,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num [cubic,mul_assoc]

theorem offset_bracket (A U : Op d) (s : ℝ) :
    bracket (A-s • (1:Op d)) U = bracket A U := by
  rw [bracket,bracket,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  abel

end Matrix
end Frequency
end Kitaev
