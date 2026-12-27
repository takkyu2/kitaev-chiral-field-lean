module

public import Chiral.RealWaves

/-!
# A real-space Dirac equation for a family of odd legs on the honeycomb
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Wick
open Majorana Coupled
open scoped MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L : ℕ} [NeZero L] {i j : Site L} {r : Cell L} {a : Axis} {e : ℝ}
variable {U : Site L → Op d} {C : Op d} {f k : Site L → ℝ}

def signAt (i : Site L) : ℂ := if i.2 then -1 else 1

def linkAt (U : Site L → Op d) (i : Site L) (a : Axis) :=
  (-Complex.I * signAt i) • (star (U i) * U (nbr i a))

def hopping (U : Site L → Op d) (a : Axis) :=
  Complex.I • ∑ p : Cell L, star (U (p,false)) * U (p+offset L a,true)

def free (U : Site L → Op d) (e : ℝ) :=
  (∑ a, hopping U a) - e • (1:Op d)

omit [NeZero L] in
theorem neighbor_neighbor (i : Site L) (a : Axis) : nbr (nbr i a) a = i := by
  obtain ⟨p,u⟩ := i
  cases u <;> simp [nbr]

omit [NeZero L] in
theorem sign_neighbor (i : Site L) (a : Axis) : signAt (nbr i a) = -signAt i := by
  cases i with | mk p u => cases u <;> simp [nbr,signAt]

omit [NeZero L] in
theorem sign_sq (i : Site L) : signAt i * signAt i = 1 := by
  unfold signAt; split <;> simp

omit [NeZero L] in
theorem link_star (h : Legs U) (i : Site L) (a : Axis) : star (linkAt U i a) = linkAt U i a := by
  have hs : star (signAt i) = signAt i := by unfold signAt; split <;> simp
  rw [linkAt,star_smul,star_mul,star_mul,star_star,h.skew _ _ (nbr_ne i a),
    hs,star_neg,Complex.star_def,Complex.conj_I,neg_neg,mul_comm (signAt i),neg_mul,neg_smul,smul_neg]

omit [NeZero L] in
theorem link_foot (h : Legs U) (i : Site L) (a : Axis) :
    linkAt U i a = (-Complex.I) •
      (star (U (foot i a,false)) * U (foot i a+offset L a,true)) := by
  cases i with | mk p u =>
    cases u
    · simp [linkAt,signAt,foot,nbr]
    simp only [linkAt,signAt,foot,nbr,ite_true,sub_add_cancel,mul_neg,mul_one,neg_neg]
    rw [h.skew _ _ (by simp : (p,true) ≠ (p-offset L a,false)),neg_smul,smul_neg]

theorem free_star (h : Legs U) (e : ℝ) : star (free U e) = free U e := by
  have hh (a : Axis) : hopping U a = -(∑ p : Cell L, linkAt U (p,false) a) := by
    simp [hopping,linkAt,signAt,nbr,Finset.smul_sum]
  simp only [free,hh,star_sub,star_sum,star_neg,link_star h,star_smul,star_one,star_trivial e]

theorem hopping_move (h : Legs U) (i : Site L) (a : Axis) :
    U i * hopping U a - hopping (star U) a * U i =
      (2 * Complex.I * signAt i) • U (nbr i a) := by
  have hn (p q : Cell L) : (p,true) = (q+offset L a,true) ↔ p-offset L a = q := by
    simp [sub_eq_iff_eq_add]
  rw [hopping,hopping,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [Pi.star_apply,star_star,h.move,Finset.sum_sub_distrib]
  obtain ⟨p,u⟩ := i
  cases u
  · simp [signAt,nbr,smul_smul,mul_comm]
  simp only [hn]
  simp [signAt,nbr,smul_smul,mul_comm]

theorem free_move (h : Legs U) (i : Site L) (e : ℝ) :
    U i * free U e - free (star U) e * U i =
      ∑ a, (2 * Complex.I * signAt i) • U (nbr i a) := by
  simp only [free,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,
    sub_sub_sub_cancel_right,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,hopping_move h]

end Wick
end Kitaev
