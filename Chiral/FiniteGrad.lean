module

public import Chiral.MixCompare

/-!
# Graded differences and their contraction along one-particle vectors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell
open scoped MatrixOrder

open scoped Kronecker
variable {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C D : n → Op d} {X Y Z J F R : Op d} {e : Bit} {B E G : Op n}
variable {V W T : Op (d × d)}

def grad (A : Op d) (e : Bit) : Op d →ₗ[ℂ] Op d where
  toFun X := A*X - sign₂ e • (X*A)
  map_add' X Y := by rw [mul_add,add_mul,smul_add,add_sub_add_comm]
  map_smul' z X := by rw [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,smul_comm (sign₂ e),smul_sub]

theorem grad_def (A : Op d) (e : Bit) (X : Op d) : grad A e X = A*X - sign₂ e • (X*A) := rfl
theorem grad_zero {A : Op d} : grad A e X = 0 ↔ Cross A X e := sub_eq_zero

theorem grad_parity {A : Op d} (hc : Cross J A 1) (hx : Cross J X e) :
    Cross J (grad A e X) (1+e) := by
  have ha := hc.mul_right hx
  have hb := (hx.mul_right hc).smul_right (sign₂ e)
  rw [add_comm e] at hb
  unfold Cross at *
  rw [grad_def,mul_sub,ha,hb,sub_mul,smul_sub]

theorem same_parity {A : Op d} (_ha : Reflection A) (hx : Cross A X e) : Cross A (grad A e X) (1+e) := by
  rw [grad_zero.mpr hx]
  simp [Cross]

def Small (C : n → Op d) (I : Finset n) (e : Bit) (X : Op d) :=
  ∀ i, i ∉ I → Cross (C i) X e

variable {I : Finset n}

omit [Fintype n] in
theorem Small.derive (hg : Graded C J) (hs : Small C I e X) (i : n) :
    Small C I (1+e) (grad (C i) e X) := by
  intro j hj
  by_cases h : j=i
  · subst j; exact same_parity (hg.gen _) (hs i hj)
  exact grad_parity (cross_one.mpr (hg.skew _ _ h)) (hs _ hj)

def evalRow (C : n → Op d) (u : n → ℂ) := ∑ i, u i • C i
def length (u : n → ℂ) := Real.sqrt (∑ i, ‖u i‖^2)

omit [DecidableEq n] in
theorem length_nonneg (u : n → ℂ) : 0 ≤ length u := Real.sqrt_nonneg _

omit [DecidableEq n] in
theorem length_sq (u : n → ℂ) : length u ^ 2 = ∑ i, ‖u i‖^2 := Real.sq_sqrt (by positivity)

theorem eval_norm [Nonempty d] (h : Legs C) (u : n → ℂ) :
    ‖evalRow C u‖ ≤ 2*length u := by
  cases isEmpty_or_nonempty n
  · simp [evalRow,length]
  obtain ⟨i⟩ := ‹Nonempty n›
  let A : Op n := of fun _ j => u j
  have he : (A * star A) i i = ((∑ j, ‖u j‖^2 : ℝ):ℂ) := by
    simp only [A,Matrix.mul_apply,Matrix.star_apply,of_apply,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
  have ht := row_norm_sq h A i
  rw [he,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at ht
  change ‖evalRow C u‖^2 ≤ _ at ht
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (length_nonneg _))
  rw [mul_pow,length_sq]
  nlinarith [show 0 ≤ ∑ j, ‖u j‖^2 by positivity]

def contract (C : n → Op d) (u : n → ℂ) (e : Bit) (X : Op d) :=
  ∑ i, u i • grad (C i) e X

omit [DecidableEq n] in
theorem contract_eq (C : n → Op d) (u : n → ℂ) (e : Bit) (X : Op d) :
    contract C u e X = grad (evalRow C u) e X := by
  simp only [contract,grad_def,evalRow,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,smul_comm _ (sign₂ e)]

theorem unit_sign (e : Bit) : ‖sign₂ e‖ = 1 := by
  by_cases h : e=0 <;> simp [sign₂,h]

theorem contract_norm [Nonempty d] (h : Legs C) (u : n → ℂ) (e : Bit) (X : Op d) :
    ‖contract C u e X‖ ≤ 4*length u*‖X‖ := by
  rw [contract_eq,grad_def]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,unit_sign,one_mul]
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  nlinarith only [mul_le_mul_of_nonneg_right (eval_norm h u) (norm_nonneg X)]

omit [DecidableEq d] in
theorem sum_cross {α : Type} (s : Finset α) (f : α → Op d) (h : ∀ i ∈ s, Cross J (f i) e) :
    Cross J (∑ i ∈ s, f i) e := by
  unfold Cross at *
  rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl h

omit [DecidableEq n] in
theorem contract_parity (hg : Graded C J) (hx : Cross J X e) (u : n → ℂ) :
    Cross J (contract C u e X) (1+e) :=
  sum_cross _ _ fun i _ => (grad_parity (cross_one.mpr (hg.neg i)).symm hx).smul_right _

theorem Small.contracts (hg : Graded C J) (hs : Small C I e X) (u : n → ℂ) :
    Small C I (1+e) (contract C u e X) :=
  fun j hj => sum_cross _ _ fun i _ => (hs.derive hg i j hj).smul_right _

end Soft
end Kitaev
