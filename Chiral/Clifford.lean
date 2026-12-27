module

public import Chiral.Parity

/-!
# Positive quadratic forms and the even Clifford algebra
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Majorana
open scoped MatrixOrder
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

variable {U : n → Op d} {A B P : Op n}

omit [Fintype n] [DecidableEq n] in
theorem Legs.dual (h : Legs U) : Legs (star U) where
  unit i := ⟨by simp [(h.unit i).2],by simp [(h.unit i).1]⟩
  skew i j hij := by
    simp only [Pi.star_apply, star_star]
    have he := congrArg (fun T => U i * T * star (U i)) (h.skew i j hij)
    rw [← mul_assoc,(h.unit i).2,one_mul,mul_neg,neg_mul,← mul_assoc (U i),mul_assoc _ (U i),
      (h.unit i).2,mul_one] at he
    rw [he, neg_neg]

omit [Fintype n] in
theorem Legs.car (h : Legs U) (i j : n) :
    star (U i) * U j + star (U j) * U i = if i = j then 2 else 0 := by
  by_cases he : i = j
  · subst j
    simp [(h.unit i).1, one_add_one_eq_two]
  simp [he,h.skew i j he]

omit [Fintype n] in
theorem Legs.move (h : Legs U) (i j k : n) :
    U i * (star (U j) * U k) - U j * star (U k) * U i =
    (if i = j then (2:ℂ) • U k else 0) - (if i = k then (2:ℂ) • U j else 0) := by
  have h₁ := congrArg (· * U k) (h.dual.car i j)
  have h₂ := congrArg (U j * ·) (h.car i k)
  simp only [Pi.star_apply,star_star,add_mul,mul_add,mul_assoc,ite_mul,mul_ite,two_mul,mul_two,
    zero_mul,mul_zero] at h₁ h₂
  simp only [mul_assoc,two_smul,← h₁,← h₂]
  abel

def row (U : n → Op d) (A : Op n) (i : n) := ∑ j, A i j • U j

/-- The normalization is fixed so that a one-particle projection encodes
one unit of excitation, and a skew hopping encodes the corresponding bond. -/
def form (U : n → Op d) : Op n →ₗ[ℂ] Op d where
  toFun M := (2:ℂ)⁻¹ • ∑ i, ∑ j, M i j • (star (U i) * U j)
  map_add' X Y := by simp [add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' z X := by simp [mul_smul,Finset.smul_sum,smul_comm z (2:ℂ)⁻¹]

omit [DecidableEq n] [DecidableEq d] in
theorem form_eq (U : n → Op d) (A : Op n) :
    form U A = (2:ℂ)⁻¹ • ∑ i, ∑ j, A i j • (star (U i) * U j) := rfl

omit [DecidableEq n] [DecidableEq d] in
theorem form_real (U : n → Op d) (A : Op n) (t : ℝ) :
    form U (t • A) = t • form U A := by
  rw [← Complex.coe_smul t A,map_smul,Complex.coe_smul]

omit [DecidableEq n] in
theorem form_star (U : n → Op d) (A : Op n) : star (form U A) = form U (star A) := by
  simp only [form_eq,star_smul,star_inv₀,star_ofNat,star_sum,star_mul,star_star,
    Matrix.star_apply]
  rw [Finset.sum_comm]

omit [DecidableEq n] in
theorem form_sq (U : n → Op d) (A : Op n) :
    form U (star A * A) = (2:ℝ)⁻¹ • ∑ k, star (row U A k) * row U A k := by
  rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [form_eq, Matrix.mul_apply,Matrix.star_apply, Finset.sum_smul, row,
    star_sum,star_smul,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Finset.sum_comm]
    simp only [mul_comm (star _)]

theorem form_nonneg (U : n → Op d) (h : 0 ≤ A) : 0 ≤ form U A := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [form_sq]
  exact smul_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (Finset.sum_nonneg fun i _ => star_mul_self_nonneg _)

theorem form_mono (U : n → Op d) (h : A ≤ B) : form U A ≤ form U B := by
  simpa only [map_sub,sub_nonneg] using form_nonneg U (sub_nonneg.mpr h)

theorem Legs.transpose (h : Legs U) (A : Op n) :
    form U A + form U Aᵀ = trace A • (1 : Op d) := by
  rw [form_eq,form_eq,← smul_add,Finset.sum_comm (f := fun i j =>
    Aᵀ i j • (star (U i) * U j))]
  simp only [← Finset.sum_add_distrib,Matrix.transpose_apply,← smul_add,h.car,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.sum_smul]
  change (2:ℂ)⁻¹ • trace A • (2:Op d) = _
  rw [smul_comm,show (2:Op d) = (2:ℂ) • (1:Op d) by rw [two_smul,one_add_one_eq_two],inv_smul_smul₀ (by norm_num)]

theorem Legs.sym (h : Legs U) (ha : Aᵀ = A) :
    form U A = (2:ℂ)⁻¹ • trace A • (1 : Op d) := by
  rw [← h.transpose A,ha,← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

theorem Legs.move_form (h : Legs U) (A : Op n) (i : n) :
    U i * form U A - form (star U) A * U i = row U (A-Aᵀ) i := by
  simp only [form_eq, Pi.star_apply,star_star,Matrix.mul_smul,Matrix.smul_mul,
    Finset.mul_sum,Finset.sum_mul,← smul_sub,← Finset.sum_sub_distrib,h.move]
  simp only [row,smul_sub,smul_ite,smul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.sub_apply,Matrix.transpose_apply,
    sub_smul,Finset.smul_sum,smul_comm _ (2:ℂ),smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq n] [DecidableEq d] [Fintype d] in
theorem row_mul (U : n → Op d) (A B : Op n) (i : n) :
    row U (A * B) i = ∑ j, A i j • row U B j := by
  simp only [row,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

omit [DecidableEq n] [DecidableEq d] in
theorem form_row (U : n → Op d) (A : Op n) :
    form U A = (2:ℂ)⁻¹ • ∑ i, star (U i) * row U A i := by
  simp only [form_eq,row,Finset.mul_sum,Matrix.mul_smul]

omit [DecidableEq n] [DecidableEq d] in
theorem form_product (U : n → Op d) (A B : Op n) :
    (2:ℂ)⁻¹ • ∑ i, row (star U) A i * row U B i = form U (Aᵀ * B) := by
  rw [form_row]
  simp only [row_mul, Matrix.transpose_apply, Finset.mul_sum,Matrix.mul_smul]
  conv_lhs => arg 2; arg 2; ext i; rw [row,Finset.sum_mul]
  simp only [Matrix.smul_mul,Pi.star_apply]
  rw [Finset.sum_comm]

theorem Legs.row_move (h : Legs U) (A B : Op n) (i : n) :
    row U A i * form U B - form (star U) B * row U A i =
      row U (A * (B-Bᵀ)) i := by
  rw [row_mul,row, Finset.sum_mul, Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,h.move_form]

theorem Legs.lie (h : Legs U) (A : Op n) (hb : Bᵀ = -B) :
    form U A * form U B - form U B * form U A = (2:ℂ) • form U (A*B-B*A) := by
  have hx (i : n) : star (U i) * row U A i * form U B -
      form U B * (star (U i) * row U A i) =
      star (U i) * row U (A * (B-Bᵀ)) i + row (star U) (B-Bᵀ) i * row U A i := by
    have ha := h.dual.move_form B i
    simp only [Pi.star_apply,star_star] at ha
    rw [← ha,← h.row_move]
    noncomm_ring
  rw [form_row U A,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib]
  simp only [hx,Finset.sum_add_distrib,smul_add,form_product]
  rw [← form_row,Matrix.transpose_sub,Matrix.transpose_transpose,hb,
    sub_neg_eq_add,mul_add,sub_mul,neg_mul,map_add,map_sub,map_sub,map_neg,two_smul]
  abel

end Majorana
end Kitaev
