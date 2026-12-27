module

public import Chiral.Pairing

/-!
# Multilinearity of Wick contraction with repeated or rephased legs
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

def tint (s : ι → ℂ) (l : List ι) := (l.map s).prod

theorem tint_append (s : ι → ℂ) (l v : List ι) :
    tint s (l++v) = tint s l * tint s v := by simp [tint]

def tinted (s : ι → ℂ) (M : ι → ι → ℂ) (i j : ι) := s i * M i j * s j

theorem scale_contract (s : ι → ℂ) (M : ι → ι → ℂ) (E : List ι → ℂ)
    (i : ι) (p l : List ι) :
    contract (tinted s M) (fun w => tint s w * E w) i p l =
      s i * tint s p * tint s l * contract M E i p l := by
  induction l generalizing p with
  | nil => simp [contract]
  | cons j l ih =>
    rw [contract,contract,ih,tint_append,tint_append]
    simp only [tint,tinted,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring

theorem scale_expansion (s : ι → ℂ) (M : ι → ι → ℂ) (k : ℕ) (l : List ι) :
    expansion (tinted s M) k l = tint s l * expansion M k l := by
  induction k generalizing l with
  | zero => cases l <;> simp [expansion,tint]
  | succ k ih =>
    cases l with
    | nil => simp [expansion,tint]
    | cons i l =>
      rw [expansion,expansion,show expansion (tinted s M) k =
        fun w => tint s w * expansion M k w from funext ih,scale_contract]
      simp [tint]

theorem scale_wick (s : ι → ℂ) (M : ι → ι → ℂ) (l : List ι) :
    wick (tinted s M) l = tint s l * wick M l := scale_expansion s M _ l

theorem scale_word (s : ι → ℂ) (C : ι → Op d) (l : List ι) :
    word l (fun i => s i • C i) = tint s l • word l C := by
  induction l with
  | nil => simp [tint]
  | cons i l ih =>
    rw [word_cons,word_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

end QuasiFree
end Kitaev
