module

public import Chiral.Generator

/-!
# Transpose symmetry of the Hermitian Majorana matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter

variable {d : Type} [Fintype d] [DecidableEq d]
variable {X Y A B C : Op d}

omit [Fintype d] [DecidableEq d] in
theorem skew_link (hx : star X = Xᵀ) : (link X)ᵀ = -link X := by
  rw [link,star_smul,Complex.star_def,Complex.conj_I,hx,fromBlocks_transpose,
    fromBlocks_neg]
  simp [Matrix.transpose_smul]

omit [DecidableEq d] in
theorem current_bracket (ha : star A = A) (hb : star B = B) (hc : star C = C) :
    current A B C = Complex.I • ((A*B-B*A) + (B*C-C*B) + (C*A-A*C)) := by
  rw [current,loop,star_add,star_add,star_mul,star_mul,star_mul,ha,hb,hc]
  congr 1
  abel

omit [DecidableEq d] in
theorem skew_bracket (ha : Aᵀ = -A) (hb : Bᵀ = -B) :
    (A*B-B*A)ᵀ = -(A*B-B*A) := by
  rw [transpose_sub,transpose_mul,transpose_mul,ha,hb,neg_mul_neg,neg_mul_neg,neg_sub]

theorem skew_mass (hx : star X = Xᵀ) (hy : star Y = Yᵀ) : (massOp X Y)ᵀ = -massOp X Y := by
  have h₁ := skew_link (X := (1:Op d)) (by simp)
  rw [massOp,current_bracket (link_star _) (link_star _) (link_star _),Matrix.transpose_smul,
    transpose_add,transpose_add,skew_bracket (skew_link hx) (skew_link hy),
    skew_bracket (skew_link hy) h₁,skew_bracket h₁ (skew_link hx),← neg_add,← neg_add,smul_neg]

theorem skew_generator (hx : star X = Xᵀ) (hy : star Y = Yᵀ) (x y κ : ℝ) :
    (generator x y κ X Y)ᵀ = -generator x y κ X Y := by
  have h₁ := skew_link (X := (1:Op d)) (by simp)
  simp only [generator,kinetic,transpose_add,Matrix.transpose_smul,h₁,skew_link hx,skew_link hy,
    skew_mass hx hy,smul_neg,← neg_add]

end Matter
end Kitaev
