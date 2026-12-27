module

public import Chiral.RibbonOperator
public import Chiral.RibbonOverlap

/-!
# Exact band algebra and the Ising overlap matrix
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

variable {c : Triad d}

/-- Fusion on the band with identity P. F represents the fermion and S
the noninvertible generator. The crossing relations concern different directions. -/
structure Ising (P : Op d) (F S : Bool → Op d) : Prop where
  saF : ∀ a, star (F a) = F a
  saS : ∀ a, star (S a) = S a
  squareF : ∀ a, F a * F a = P
  absorb : ∀ a, F a * S a = S a
  absorb' : ∀ a, S a * F a = S a
  squareS : ∀ a, S a * S a = P + F a
  cross : ∀ a, F a * S (!a) = -(S (!a) * F a)
  nonzero : ∀ a, F a * S (!a) ≠ 0

omit [DecidableEq d] in
theorem Basis3.ising (h : Basis3 P c) :
    Ising P (fun a => logical c (psi a)) (fun a => logical c (sigma a)) where
  saF _ := by rw [logical_star,psi_star]
  saS _ := by rw [logical_star,sigma_star]
  squareF _ := by rw [← h.logical_mul,psi_square,h.logical_one]
  absorb _ := by rw [← h.logical_mul,psi_sigma]
  absorb' _ := by rw [← h.logical_mul,sigma_psi]
  squareS _ := by rw [← h.logical_mul,sigma_square,logical_add,h.logical_one]
  cross _ := by rw [← h.logical_mul,← h.logical_mul,cross_neg,logical_neg]
  nonzero a := by
    rw [← h.logical_mul,← logical_zero c]
    exact h.faithful.ne (cross_ne a)

/-- The overlap is determined with all relative signs. -/
def DiagonalForm (P : Op d) (c : Triad d) (F S : Bool → Op d) : Prop :=
  ∀ a,
    let U := logical c (joint a)
    star U * U = P ∧ U * star U = P ∧
    F a * U = U * logical c signs ∧
    S a * U = U * logical c values ∧
    star U * logical c (joint (!a)) = logical c overlaps

omit [DecidableEq d] in
theorem Basis3.diagonal_form (h : Basis3 P c) :
    DiagonalForm P c (fun a => logical c (psi a)) (fun a => logical c (sigma a)) := by
  intro a
  simp only [logical_star,← h.logical_mul,(joint_unit a).1,(joint_unit a).2,
    h.logical_one,diagonal_psi,diagonal_sigma,change_basis,and_self]

end Ribbon
end Kitaev
