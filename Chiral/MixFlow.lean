module

public import Chiral.Mix

/-!
# Evolution of paired Majoranas through a single complex one-particle exponential
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap NormedSpace
open scoped MatrixOrder

variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y V W J : Op d} {e : Bit} {I : Finset n}

variable {A B : Op n}

def spinor (C D : n → Op d) (i : n) := C i + Complex.I • D i

def phaseRun (A : Op n) (t : ℝ) := flow (Complex.I • A) t

theorem phaseRun_unit (ha : star A = A) (t : ℝ) : phaseRun A t ∈ unitary (Op n) := by
  apply flow_unit
  rw [star_smul,ha,Complex.star_def,Complex.conj_I,neg_smul]

theorem mix_spinor (h : Pair C D) (hs : Aᵀ = A) (i : n) :
    mix C D A * spinor C D i - spinor C D i * mix C D A =
      Complex.I • row (spinor C D) A i := by
  have he : row (spinor C D) A i = row C A i + Complex.I • row D A i := by
    simp only [Majorana.row,spinor,smul_add,Finset.sum_add_distrib,Finset.smul_sum,
      smul_comm _ Complex.I]
  rw [he,spinor,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,add_sub_add_comm,← smul_sub,
    mix_left h,mix_right h hs,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm]

theorem mix_row (h : Pair C D) (hs : Aᵀ = A) (B : Op n) (i : n) :
    mix C D A * row (spinor C D) B i - row (spinor C D) B i * mix C D A =
      row (spinor C D) (B*(Complex.I • A)) i := by
  rw [row_mul]
  have he (j : n) : row (spinor C D) (Complex.I • A) j = Complex.I • row (spinor C D) A j := by
    simp only [Majorana.row,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  simp only [he]
  conv_lhs => rw [Majorana.row,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,mix_spinor h hs]

def rowCLM (U : n → Op d) (i : n) : Op n →L[ℝ] Op d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => row U A i
    map_add' := by intro A B; simp only [Majorana.row,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro t A; simp only [Majorana.row,Matrix.smul_apply,Finset.smul_sum,
      RingHom.id_apply,smul_assoc] }

theorem follow_flow {T : Op d} (ht : star T = -T) {R : ℝ → Op d}
    (hd : ∀ s, HasDerivAt R (T * R s - R s * T) s) (t : ℝ) : dress (flow T t) (R 0) = R t := by
  let f (s : ℝ) := star (flow T s) * R s * flow T s
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hu := hasDerivAt_exp_smul_const' T s
    have he := ((hu.star.mul (hd s)).mul hu)
    convert he using 1 <;> try rfl
    simp only [Pi.mul_apply,star_mul,ht]
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) 0 t
  have hg : f 0 = R 0 := by simp [f,flow_zero]
  have hh : f t = dress (star (flow T t)) (R t) := by rw [dress,star_star]
  rw [hg,hh] at hc
  rw [hc,dress_cancel (flow_unit ht _)]

theorem mix_flow_row (h : Pair C D) (ha : star A = A) (hs : Aᵀ = A) (t : ℝ) (B : Op n) (i : n) :
    dress (flow (mix C D A) t) (row (spinor C D) B i) =
      row (spinor C D) (B*phaseRun A t) i := by
  let R := fun s => row (spinor C D) (B*phaseRun A s) i
  have hd (s : ℝ) : HasDerivAt R (mix C D A * R s - R s * mix C D A) s := by
    unfold R
    rw [mix_row h hs,mul_assoc]
    exact (rowCLM (spinor C D) i).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_exp_smul_const (Complex.I • A) s).const_mul B)
  have he := follow_flow (mix_star h ha hs) hd t
  simpa only [R,phaseRun,flow_zero,mul_one] using he

end Shell
end Kitaev
