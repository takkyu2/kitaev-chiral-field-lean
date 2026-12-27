module

public import Chiral.Under
public import Chiral.Remove

/-!
# Testing energy matches on either side of individual eigenstates
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Iteration
open Majorana FluxBound Paths Matter Shell Soft Frequency
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H J X Y Z D P Q R V W : Op d} {B F : Frame d} {s t u a b g e f : ℝ}

theorem under_row (c : Chart H) (hh : H.IsHermitian) (t : ℝ) (hx : X * H = s • X) :
    X * under c t = if s ≤ t then X else 0 := by
  have he := congrArg star hx
  rw [star_mul,hh.star_eq,star_smul,star_trivial s] at he
  have hv := congrArg star (under_action c t he)
  simpa only [star_mul,(under_proj c t).isSelfAdjoint.star_eq,star_star,apply_ite star,star_zero] using hv

theorem by_rows (F : Frame d) (h : ∀ i, pure (F i) * X = pure (F i) * Y) : X = Y := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h i
  rwa [← Finset.sum_mul,← Finset.sum_mul,sum_pure,one_mul,one_mul] at he

theorem by_columns (F : Frame d) (h : ∀ i, X * pure (F i) = Y * pure (F i)) : X = Y := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h i
  rwa [← Finset.mul_sum,← Finset.mul_sum,sum_pure,mul_one,mul_one] at he

theorem kills_on (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (h : ∀ i, val H i ≤ t → X * pure (F i) = 0) : Kills H t X := by
  let c := chart hh.star_eq
  apply kills_of_under c
  apply by_columns F
  intro i
  rw [mul_assoc,under_action c t (block_l hf i),zero_mul]
  split
  next hi => exact h i hi
  rw [mul_zero]

def EqualOn (c : Chart H) (t : ℝ) (X Y : Op d) :=
  under c t * X * under c t = under c t * Y * under c t

theorem EqualOn.test {c : Chart H} (h : EqualOn c t X Y) (hh : H.IsHermitian)
    (hp : P*H = s • P) (hq : H*Q = u • Q) (hs : s ≤ t) (hu : u ≤ t) :
    P*X*Q = P*Y*Q := by
  have hv := congrArg (fun A => P*A*Q) h
  rwa [← mul_assoc,← mul_assoc,under_row c hh t hp,ite_eq_left hs,mul_assoc _ (under _ _),
    under_action c t hq,ite_eq_left hu,← mul_assoc P (under _ _ * Y),← mul_assoc P (under _ _),
    under_row c hh t hp,ite_eq_left hs,mul_assoc _ (under _ _),under_action c t hq,ite_eq_left hu] at hv

theorem equal_on (c : Chart H) (hh : H.IsHermitian) (hf : Diagonalizes H F)
    (h : ∀ i j, val H i ≤ t → val H j ≤ t → pure (F i)*X*pure (F j) = pure (F i)*Y*pure (F j)) :
    EqualOn c t X Y := by
  apply by_blocks F
  intro i j
  simp only [← mul_assoc,mul_assoc (_ * X) (under _ _),mul_assoc (_ * Y) (under _ _),
    under_row c hh t (block_r hh hf i),under_action c t (block_l hf j)]
  split_ifs with hi hj
  · exact h i j hi hj
  all_goals simp

end Iteration
end Kitaev
