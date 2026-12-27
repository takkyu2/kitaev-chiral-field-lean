module

public import Chiral.Generator

/-!
# Direct sums of two-by-two fibres in sublattice order
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Matter
open FluxBound Bloch Real
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
omit [Fintype ι]
theorem fibres_one : fibres (fun _ : ι => 1) = 1 := by
  simp [fibres,fromBlocks_one]

theorem fibres_add (A B : ι → Op (Fin 2)) :
    fibres (fun i => A i + B i) = fibres A + fibres B := by
  simp only [fibres,fromBlocks_add,diagonal_add,Matrix.add_apply]

theorem fibres_sub (A B : ι → Op (Fin 2)) :
    fibres (fun i => A i - B i) = fibres A - fibres B := by
  ext i j
  cases i <;> cases j <;> simp [fibres,diagonal_apply] <;> split <;> simp

theorem fibres_smul {α : Type} [Monoid α] [DistribMulAction α ℂ] (a : α)
    (A : ι → Op (Fin 2)) :
    fibres (fun i => a • A i) = a • fibres A := by
  simp only [fibres,fromBlocks_smul,← diagonal_smul,Matrix.smul_apply]
  rfl

theorem fibres_star (A : ι → Op (Fin 2)) :
    fibres (fun i => star (A i)) = star (fibres A) := by
  simp only [fibres,star_eq_conjTranspose,fromBlocks_conjTranspose,
    diagonal_conjTranspose,conjTranspose_apply]
  rfl
end

theorem fibres_mul (A B : ι → Op (Fin 2)) :
    fibres (fun i => A i * B i) = fibres A * fibres B := by
  simp only [fibres,fromBlocks_multiply,diagonal_mul_diagonal,
    diagonal_add,Matrix.mul_apply,Fin.sum_univ_two]

theorem fibres_current (A B C : ι → Op (Fin 2)) :
    fibres (fun i => current (A i) (B i) (C i)) = current (fibres A) (fibres B) (fibres C) := by
  simp only [current,loop,fibres_smul,fibres_sub,fibres_star,fibres_add,fibres_mul]

theorem fibres_pow (A : ι → Op (Fin 2)) (n : ℕ) :
    fibres (fun i => (A i)^n) = (fibres A)^n := by
  induction n with
  | zero => simp [fibres_one]
  | succ n ih => simp only [pow_succ,fibres_mul,ih]

omit [DecidableEq ι] in
theorem dress_star (U A : Op ι) : star (dress U A) = dress U (star A) := by
  rw [dress,star_mul,star_star,star_mul,← mul_assoc]; rfl

theorem link_dress (U A : Op ι) : link (dress U A) = dress (twice U) (link A) := by
  rw [link,link,← dress_smul,dress_star]
  simp [dress,twice,star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply]

theorem current_dress {Z : Op ι} (hZ : Z ∈ unitary (Op ι)) (U V W : Op ι) :
    current (dress Z U) (dress Z V) (dress Z W) = dress Z (current U V W) := by
  simp only [current,loop,← dress_mul hZ,← dress_add,dress_star,dress_smul,dress_sub]

theorem generator_dress {U : Op ι} (hu : U ∈ unitary (Op ι)) (x y κ : ℝ) (X Y : Op ι) :
    generator x y κ (dress U X) (dress U Y) = dress (twice U) (generator x y κ X Y) := by
  have hc : dress (twice U) (link 1) = link 1 := by rw [← link_dress,dress_one hu]
  have hm : massOp (dress U X) (dress U Y) = dress (twice U) (massOp X Y) := by
    rw [massOp,massOp,← current_dress (twice_unit hu),hc,link_dress,link_dress]
  simp only [generator,kinetic,link_dress,hm,dress_add,dress_smul,hc]

end Matter
end Kitaev
