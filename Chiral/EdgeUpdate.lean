module

public import Chiral.LogWitness

/-!
# A signed pair of rank-one updates to an invertible matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect
open Grid FluxBound
variable {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]

def legs (a b : d) : Matrix d (Fin 2) ℂ :=
  Matrix.of fun i k => if i = (if k = 0 then a else b) then 1 else 0

def arms (a b : d) : Matrix (Fin 2) d ℂ :=
  Matrix.of fun k i => if (if k = 0 then b else a) = i then (if k = 0 then -2 else 2) else 0

omit [Fintype d] in
theorem outer (a b : d) :
    legs a b * arms a b = single a b (-2:ℂ) + single b a 2 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp [legs,arms,single_apply,ite_mul]
  split_ifs <;> first | rfl | grind

theorem sample (a b : d) (N : Op d) (k l : Fin 2) :
    (arms a b * (N * legs a b)) k l =
      (if k = 0 then -2 else 2) * N (if k = 0 then b else a) (if l = 0 then a else b) := by
  simp [arms,legs,Matrix.mul_apply,ite_mul,mul_ite]

theorem update {M N : Op d} (hi : M*N = 1) (a b : d) :
    (M + (single a b (-2) + single b a 2)).det = M.det *
      ((1-2*N b a)*(1+2*N a b)+4*N a a*N b b) := by
  have he : M + (single a b (-2:ℂ) + single b a 2) =
      M * (1 + N * legs a b * arms a b) := by
    rw [mul_add,mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,outer]
  rw [he,det_mul,det_one_add_mul_comm,det_fin_two]
  congr 1
  simp [sample]
  ring

def block (x : ℝ) (T : Op d) := fromBlocks 1 T (-star T) (x • (1:Op d))

theorem block_det (x : ℝ) (T : Op d) : (block x T).det = (pen x T).det := by
  simp [block,pen]

def reflectAt (T : Op d) (i j : d) := T - single i j 2

omit [Fintype d] in
theorem block_update (x : ℝ) (T : Op d) (i j : d) :
    block x (reflectAt T i j) = block x T +
      (single (Sum.inl i) (Sum.inr j) (-2) + single (Sum.inr j) (Sum.inl i) 2) := by
  ext (a|a) (b|b) <;>
    simp [block,reflectAt,star_eq_conjTranspose,single_apply,sub_eq_add_neg,and_comm]
  all_goals split_ifs <;> first | rfl | grind

end Defect
end Kitaev
