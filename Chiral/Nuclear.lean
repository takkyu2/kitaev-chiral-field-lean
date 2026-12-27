module

public import Chiral.FiniteGrad

/-!
# Finite rank decompositions and Clifford contraction without an ambient dimension loss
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

variable {a b c : ℝ}

def rankTerm (u v : n → ℂ) : Op n := of fun i j => u i * v j

inductive Nuclear : Op n → ℝ → Prop
  | zero : Nuclear 0 0
  | single (u v : n → ℂ) : Nuclear (rankTerm u v) (length u * length v)
  | add {A B : Op n} {a b : ℝ} : Nuclear A a → Nuclear B b → Nuclear (A+B) (a+b)
  | raise {A : Op n} {a b : ℝ} : Nuclear A a → a ≤ b → Nuclear A b

omit [DecidableEq n] in
theorem Nuclear.nn (h : Nuclear B b) : 0 ≤ b := by
  induction h with
  | zero => exact le_rfl
  | single u v => exact mul_nonneg (length_nonneg _) (length_nonneg _)
  | add _ _ ha hb => exact add_nonneg ha hb
  | raise _ he ha => exact ha.trans he

omit [DecidableEq n] in
theorem Nuclear.sum {α : Type} {s : Finset α} {f : α → Op n} {g : α → ℝ}
    (h : ∀ i ∈ s, Nuclear (f i) (g i)) : Nuclear (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def pairing (f : n → Op d) (D : n → Op d) (B : Op n) :=
  ∑ i, row f B i * D i

omit [DecidableEq n] [DecidableEq d] in
theorem pairing_single (f : n → Op d) (D : n → Op d) (u v : n → ℂ) :
    pairing f D (rankTerm u v) = evalRow f v * evalRow D u := by
  have he (i : n) : row f (rankTerm u v) i = u i • evalRow f v := by
    simp only [Majorana.row,rankTerm,of_apply,mul_smul,evalRow,Finset.smul_sum]
  rw [pairing]
  simp only [he,Matrix.smul_mul]
  conv_rhs => rhs; rw [evalRow]
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul]

omit [DecidableEq n] in
theorem pairing_add (f : n → Op d) (D : n → Op d) (B E : Op n) :
    pairing f D (B+E) = pairing f D B + pairing f D E := by
  simp only [pairing,Majorana.row,Matrix.add_apply,add_smul,Finset.sum_add_distrib,add_mul]

theorem Nuclear.pairing_le [Nonempty d] (h : Nuclear B b) (hd : Legs D)
    (ha : 0 ≤ a) {f : n → Op d} (hf : ∀ v, ‖evalRow f v‖ ≤ a * length v) :
    ‖pairing f D B‖ ≤ 2*b*a := by
  induction h with
  | zero => simp [pairing,Majorana.row]
  | single u v =>
    rw [pairing_single]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hf v) (eval_norm hd u) (norm_nonneg _)
      (mul_nonneg ha (length_nonneg _))).trans_eq (by ring))
  | add _ _ ha hb =>
    rw [pairing_add]
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  | raise _ he hh => exact hh.trans (by gcongr)

end Soft
end Kitaev
