module

public import Chiral.NodeOdd
public import Chiral.SpinRatio

/-!
# Extension through the three flux pairs incident at the star center
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency Wick
open scoped MatrixOrder

open Topology
variable {L : ℕ} [NeZero L] {g : Gauge L} {p q : Cell L} {i j : Site L} {a b : Axis}
variable {Q P X Y Z V H T : Obs L} {f k l : Site L → ℝ} {r m n : ℕ} {x y u v w d : ℝ}
variable {D : Frame (Space L)} {z : ℂ}

open Coupled

def fan (i : Site L) (X : Obs L) := X + ∑ a, pull X i a

theorem fan_spin (i : Site L) (X : Obs L) (a : Axis) : Commute (fan i X) (σ i a) := by
  let A := X+Pauli.swap (i,false) X
  have ht : Pauli.swap (i,true) (Pauli.swap (i,false) X) = pull X i 1 := by
    change σ i 2 * (σ i 0 * X * σ i 0) * σ i 2 = _
    rw [← mul_assoc,← mul_assoc,show σ i 2 * σ i 0 = Complex.I • σ i 1 from σ_cyclic i 2,
      mul_assoc _ (σ i 0),show σ i 0 * σ i 2 = -(Complex.I • σ i 1) from σ_countercyclic i 2,
      Matrix.smul_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Complex.I_mul_I,neg_one_smul,neg_neg]
    rfl
  have he : fan i X = A + Pauli.swap (i,true) A := by
    rw [fan,Fin.sum_univ_three,show Pauli.swap (i,true) A =
      pull X i 2+pull X i 1 by rw [← ht]; exact (by unfold A Pauli.swap; rw [mul_add,add_mul]; rfl)]
    change _ = X+pull X i 0+_
    abel
  rw [he]
  apply Propagation.all_axes
  intro b
  cases b
  · exact (Pauli.swap_sum (i,false) X).add_left (Pauli.swap_preserves _ (Pauli.swap_sum _ _))
  exact Pauli.swap_sum _ _

theorem sector_field (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (i : Site L) (a : Axis) :
    sector g * σ i a * sector g = 0 := by
  have hf := flat_sector hL hg
  have ht := congrArg star hf
  rw [star_mul,(sector_herm _).star_eq,(flat_proj _).isSelfAdjoint.star_eq] at ht
  have he := congrArg (fun B => sector g * B * sector g) (field_zero hl i a)
  rwa [mul_zero,zero_mul,← mul_assoc,← mul_assoc,ht,mul_assoc _ (flat _),hf] at he

theorem fan_side (hL : 2 ≤ L) (hl : Even L) (hg : nflux g = 0) (i : Site L)
    (hc : Commute X (sector g)) :
    fan i (X*sector g) * sector g = X * sector g ∧
      sector g * fan i (X*sector g) = X * sector g := by
  have hp := (sector_proj g).isIdempotentElem.eq
  constructor
  · rw [fan,add_mul,mul_assoc,hp,Finset.sum_mul,Finset.sum_eq_zero,add_zero]
    intro a _
    rw [pull,← mul_assoc,mul_assoc,mul_assoc,← mul_assoc (sector g),
      sector_field hL hl hg,mul_zero]
  rw [fan,mul_add,← mul_assoc,← hc.eq,mul_assoc,hp,Finset.mul_sum,Finset.sum_eq_zero,add_zero]
  intro a _
  rw [pull,hc.eq,← mul_assoc,← mul_assoc (σ i a),← mul_assoc,← mul_assoc,sector_field hL hl hg,zero_mul,zero_mul]

theorem fan_comm (hc : Commute X V) (hh : ∀ a, Commute X (pull V i a)) :
    Commute (fan i X) V := by
  apply hc.add_left
  refine Commute.sum_left _ _ _ fun a _ => ?_
  have he := congrArg (fun Y => σ i a * Y * σ i a) (hh a).eq
  simp only [pull,mul_assoc,σ_sq,mul_one] at he
  change (σ i a*X*σ i a)*V = V*(σ i a*X*σ i a)
  simp only [mul_assoc]
  simpa only [← mul_assoc,σ_sq,one_mul,mul_one] using he

end PlaneSpin
end Kitaev
