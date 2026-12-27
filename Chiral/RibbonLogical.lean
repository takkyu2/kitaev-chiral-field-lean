module

public import Chiral.RibbonUnitary

/-!
# The faithful three by three matrix algebra in the spin band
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

abbrev M3 := Op (Fin 3)

def columns (c : Triad d) : Matrix d (Fin 3) ℂ := Matrix.of fun i j => (c j).ofLp i

def logical (c : Triad d) (A : M3) := columns c * A * (columns c)ᴴ

variable {c : Triad d} {M N : M3}

omit [DecidableEq d] in
theorem Basis3.gram (h : Basis3 P c) : (columns c)ᴴ * columns c = 1 := by
  ext i j
  have he : ((columns c)ᴴ * columns c) i j = inner ℂ (c i) (c j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [he,Matrix.one_apply]
  split
  next e => subst j; rw [inner_self_eq_norm_sq_to_K,h.normal]; simp
  next e => exact h.orth i j e

omit [DecidableEq d] in
theorem Basis3.range_eq (h : Basis3 P c) : columns c * (columns c)ᴴ = P := by
  rw [← h.total]
  ext i j
  simp [Matrix.mul_apply,columns,pure,vecMulVec,Matrix.sum_apply]

omit [DecidableEq d] in
theorem Basis3.extract (h : Basis3 P c) (M : M3) :
    (columns c)ᴴ * logical c M * columns c = M := by
  rw [logical,← Matrix.mul_assoc,← Matrix.mul_assoc,h.gram,Matrix.one_mul,
    Matrix.mul_assoc,h.gram,Matrix.mul_one]

omit [DecidableEq d] in
theorem Basis3.faithful (h : Basis3 P c) : Function.Injective (logical c) :=
  Function.LeftInverse.injective (g := fun A => (columns c)ᴴ * A * columns c) h.extract

omit [DecidableEq d] in
theorem Basis3.logical_one (h : Basis3 P c) : logical c 1 = P := by
  rw [logical,Matrix.mul_one,h.range_eq]

omit [DecidableEq d] in
theorem Basis3.logical_mul (h : Basis3 P c) (M N : M3) :
    logical c (M*N) = logical c M * logical c N := by
  simp only [logical]
  rw [Matrix.mul_assoc (columns c * M),← Matrix.mul_assoc (columns c)ᴴ,
    ← Matrix.mul_assoc (columns c)ᴴ,h.gram,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype d] [DecidableEq d] in
theorem logical_star (c : Triad d) (M : M3) :
    star (logical c M) = logical c (star M) := by
  simp only [logical,star_eq_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype d] [DecidableEq d] in
theorem logical_add (c : Triad d) (M N : M3) :
    logical c (M+N) = logical c M + logical c N := by
  rw [logical,Matrix.mul_add,Matrix.add_mul]; rfl

omit [Fintype d] [DecidableEq d] in
theorem logical_neg (c : Triad d) (M : M3) : logical c (-M) = -logical c M := by
  simp [logical]

omit [Fintype d] [DecidableEq d] in
theorem logical_zero (c : Triad d) : logical c 0 = 0 := by simp [logical]

end Ribbon
end Kitaev
