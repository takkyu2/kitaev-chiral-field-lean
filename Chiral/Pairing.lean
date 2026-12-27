module

public import Chiral.PureChern

/-!
# Wick recursion for indexed products in a polarized Clifford representation
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace QuasiFree
open Filter Majorana Swap
open scoped MatrixOrder

open Topology
variable {ι n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
variable {C : n → Op d} {A B : Op n} {J R : Op d} {f : ι → n}

theorem continuous_contract {E : (ι → ι → ℂ) → List ι → ℂ} (hE : ∀ l, Continuous fun M => E M l)
    (i : ι) (p l : List ι) : Continuous fun M => contract M (E M) i p l := by
  induction l generalizing p with
  | nil => exact continuous_const
  | cons j l ih =>
    simp only [contract]
    exact ((continuous_apply_apply i j).mul (hE _)).sub (ih _)

theorem wick_continuous (l : List ι) : Continuous fun M : ι → ι → ℂ => wick M l := by
  suffices ∀ k : ℕ, ∀ v : List ι, Continuous fun M : ι → ι → ℂ => expansion M k v from
    this l.length l
  intro k
  induction k with
  | zero => intro v; cases v <;> exact continuous_const
  | succ k ih =>
    intro v
    cases v with
    | nil => exact continuous_const
    | cons i l => exact continuous_contract (E := fun M => expansion M k) ih i [] l

def entry (A : Op n) (f : ι → n) (i j : ι) := 2 * A (f i) (f j)

theorem slide (hc : Graded C J) (he : EmptyRows C A R)
    (f : ι → n) (i : ι) (p l : List ι) :
    mean R (word p (C ∘ f) * row C A (f i) * word l (C ∘ f)) =
      contract (entry A f) (fun w => mean R (word w (C ∘ f))) i p l := by
  induction l generalizing p with
  | nil =>
    rw [contract,word_nil,mul_one,mean_comm,mean,mul_assoc,he _,mul_zero,trace_zero]
  | cons j l ih =>
    have h := PlaneSpin.row_anticomm hc A (f i) (f j)
    have h₁ : row C A (f i) * C (f j) =
        entry A f i j • (1 : Op d) - C (f j) * row C A (f i) := by
      apply eq_sub_iff_add_eq.mpr
      rw [h,entry,mul_comm (2:ℂ),mul_smul,two_smul,one_add_one_eq_two]
    rw [contract,← ih,word_cons,Function.comp_apply,mul_assoc,← mul_assoc (row C A _),h₁,
      sub_mul,Matrix.smul_mul,one_mul,mul_sub,Matrix.mul_smul,mean_sub,mean_smul,word_append,
      word_append,word_cons,word_nil,mul_one,Function.comp_apply]
    simp only [mul_assoc]

theorem contract_congr {E F : List ι → ℂ} (M : ι → ι → ℂ) (i : ι) (p l : List ι)
    (h : ∀ v : List ι, v.length ≤ p.length + l.length → E v = F v) :
    contract M E i p l = contract M F i p l := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    rw [contract,contract,h (p++l) (by simp)]
    exact congrArg (_ - ·) (ih (p++[j]) fun v hv => h v (by simp at hv ⊢; omega))

theorem wick_eq (hc : Graded C J) (ha : Polar A) (he : EmptyRows C A R)
    (hr : State R) (f : ι → n) (l : List ι) :
    mean R (word l (C ∘ f)) = wick (entry A f) l := by
  suffices ∀ k : ℕ, ∀ v : List ι, v.length ≤ k →
      mean R (word v (C ∘ f)) = expansion (entry A f) k v from
    this l.length l le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have hh : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hh,word_nil,mean_one hr,expansion]
  | succ k ih =>
    intro v hv
    cases v with
    | nil => rw [word_nil,mean_one hr,expansion]
    | cons i v =>
      have hm := slide hc he f i [] v
      rw [word_nil,one_mul] at hm
      rw [expansion,word_cons,Function.comp_apply,← row_split C A,add_mul,mean_add,
        show mean R (row C (1-A) (f i) * word v (C ∘ f)) = 0 by
          rw [mean,← mul_assoc,he.left ha hc.gen hr,zero_mul,trace_zero],add_zero,hm]
      exact contract_congr _ _ _ _ fun w hw => ih w (by simp at hw hv; omega)

end QuasiFree
end Kitaev
