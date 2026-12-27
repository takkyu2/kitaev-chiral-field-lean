module

public import Chiral.SignPoly

/-!
# Paired spectral calculus for the finite propagation approximation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace SignApprox
open Matter Majorana
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

def scaled (G : Op d) := (16:ℝ)⁻¹ • G
def step (G : Op d) := 1 - scaled G * scaled G
def trunc (G : Op d) : ℕ → Op d
  | 0 => scaled G
  | n+1 => trunc G n + coeff (n+1) • (step G ^ (n+1) * scaled G)

def approx (G : Op d) (n : ℕ) := (2:ℝ)⁻¹ • (1 + trunc G n)

theorem eval_scaled (U : Op d) (A : d → Op (Fin 2)) :
    scaled (bundle U A) = bundle U (fun i => (16:ℝ)⁻¹ • A i) := (bundle_smul _ _ _).symm

variable {U : Op d} {A : d → Op (Fin 2)} {v : d → ℝ}

theorem eval_pow (h : Paired A v) (hu : U ∈ unitary (Op d)) (n : ℕ) :
    step (bundle U A) ^ n =
      bundle U (fun i => ((1-(v i / 16)^2)^n) • (1:Op (Fin 2))) := by
  have hs : step (bundle U A) = bundle U (fun i => (1-(v i / 16)^2) • (1:Op (Fin 2))) := by
    rw [step,eval_scaled,← bundle_mul hu,← bundle_one hu,← bundle_sub]
    congr 1
    funext i
    rw [Matrix.smul_mul,Matrix.mul_smul,h.sq,smul_smul,smul_smul,sub_smul,one_smul]
    congr 2
    ring
  induction n with
  | zero => simp [bundle_one hu]
  | succ n ih =>
    rw [pow_succ,ih,hs,← bundle_mul hu]
    simp only [Matrix.smul_mul,one_mul,smul_smul,pow_succ]

theorem eval_trunc (h : Paired A v) (hu : U ∈ unitary (Op d)) (n : ℕ) :
    trunc (bundle U A) n =
      bundle U (fun i => poly n (v i / 16) • ((v i)⁻¹ • A i)) := by
  induction n with
  | zero =>
    rw [trunc,eval_scaled]
    congr 1
    funext i
    rw [poly,smul_smul,show v i / 16 * (v i)⁻¹ = (16:ℝ)⁻¹ by
      have hp := h.pos i
      field_simp]
  | succ n ih =>
    rw [trunc,ih,eval_pow h hu,eval_scaled,← bundle_mul hu,← bundle_smul,← bundle_add]
    congr 1
    funext i
    simp only [poly,Matrix.smul_mul,one_mul,smul_smul,← add_smul]
    congr 1
    have hp := h.pos i
    field_simp

theorem error_sq (h : Paired A v) (hu : U ∈ unitary (Op d)) (n : ℕ) :
    let R := flatSign (bundle U A) - trunc (bundle U A) n
    star R * R =
      bundle U (fun i => ((1-poly n (v i / 16))^2) • (1:Op (Fin 2))) := by
  dsimp only
  rw [h.sign hu,eval_trunc h hu,← bundle_sub,← bundle_star,← bundle_mul hu]
  congr 1
  funext i
  have he (c : ℝ) (X : Op (Fin 2)) : X - c • X = (1-c) • X := by rw [sub_smul,one_smul]
  rw [he]
  simp only [star_smul,star_trivial,h.herm,Matrix.smul_mul,Matrix.mul_smul,h.sq,smul_smul]
  congr 1
  have hp := h.pos i
  field_simp

theorem op_error (h : Paired A v) (hu : U ∈ unitary (Op d)) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i, a ≤ v i / 16) (hb : ∀ i, v i ≤ 16) (n : ℕ) :
    ‖flatSign (bundle U A) - trunc (bundle U A) n‖ ≤ err a n := by
  apply le_of_sq_le_sq _ (err_pos _ _).le
  rw [sq,← CStarRing.norm_star_mul_self]
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
    (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one,error_sq h hu,
    ← bundle_one hu,← bundle_smul]
  apply bundle_order
  intro i
  exact sq_le_sq.mpr ((poly_error ha (hl i) (by linarith [hb i]) n).trans (le_abs_self _))

theorem approx_error (h : Paired A v) (hu : U ∈ unitary (Op d)) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i, a ≤ v i / 16) (hb : ∀ i, v i ≤ 16) (n : ℕ) :
    ‖occupation (bundle U A) - approx (bundle U A) n‖ ≤ err a n / 2 := by
  rw [occupation,approx,← smul_sub,add_sub_add_left_eq_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (op_error h hu ha hl hb n) (by norm_num)

theorem entry_le (B : Op d) (i j : d) : ‖B i j‖ ≤ ‖B‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  have hv : ‖v‖ = 1 := by simp [v]
  have ht := Matrix.l2_opNorm_mulVec B v
  rw [hv,mul_one] at ht
  have he := (PiLp.norm_apply_le _ i).trans ht
  simpa [v,EuclideanSpace.single,Matrix.mulVec_single_one] using he

end SignApprox
end Kitaev
