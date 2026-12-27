module

public import Chiral.Stars

/-!
# Pulling both intermediate states back by the central Pauli matrix
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

variable {a b c : Axis}

def pull (R : Obs L) (i : Site L) (a : Axis) := σ i a * R * σ i a

theorem pull_left (R : Obs L) (i : Site L) (a : Axis) :
    σ i a * R = pull R i a * σ i a := by rw [pull,mul_assoc,σ_sq,mul_one]

theorem pull_right (R : Obs L) (i : Site L) (a : Axis) :
    R * σ i a = σ i a * pull R i a := by rw [pull,← mul_assoc,← mul_assoc,σ_sq,one_mul]

theorem arm_flip (i : Site L) (h : b ≠ c) :
    arm i b * σ i c = -(σ i c * arm i b) :=
  cross_one.mp ((cross_one.mpr (σ_anticommute i h)).mul_left_comm (σ_commute (nbr_ne i b) b c))

def orientation (a b : Axis) : ℂ := if b = a+1 then Complex.I else -Complex.I

theorem spin_product (i : Site L) (hd : distinct a b c) :
    σ i a * σ i b = orientation a b • σ i c := by
  have hh : ∀ a b c, distinct a b c → (if b = a+1 then c = a+2 else a = b+1 ∧ c = b+2) := by
    decide
  have he := hh _ _ _ hd
  rw [orientation]
  split
  next ht => rw [ite_eq_left ht] at he; rw [he,ht,σ_cyclic]
  next ht => rw [ite_eq_right ht] at he; rw [he.1,he.2,σ_countercyclic,neg_smul]

theorem middle (i : Site L) (hd : distinct a b c) :
    σ i a * ends i b * σ i c = orientation a b • (1-arm i b) := by
  have he : (1+arm i b) * σ i c = σ i c * (1-arm i b) := by
    rw [add_mul,one_mul,arm_flip i (of_decide_eq_true hd).2.2,mul_sub,mul_one,sub_eq_add_neg]
  rw [ends_right,← mul_assoc,mul_assoc,he,← mul_assoc,spin_product i hd,Matrix.smul_mul,
    σ_sq,Matrix.smul_mul,one_mul]

def pathTerm (R : Obs L) (i : Site L) (a b c : Axis) :=
  orientation a b • (flat L * (1+arm i a) * pull R i a * (1-arm i b) *
    pull R i c * (1+arm i c) * flat L)

theorem one_path (R : Obs L) (i : Site L) (hd : distinct a b c) :
    cubic (flat L) R (ends i a) (ends i b) (ends i c) = pathTerm R i a b c := by
  calc
    _ = flat L * (1+arm i a) * (σ i a * R) * ends i b * (R * σ i c) * (1+arm i c) * flat L := by
      rw [cubic,ends_left i a,ends_right i c]
      simp only [mul_assoc]
    _ = flat L * (1+arm i a) * pull R i a * (σ i a * ends i b * σ i c) *
          pull R i c * (1+arm i c) * flat L := by
      rw [pull_left R i a,pull_right R i c]
      simp only [mul_assoc]
    _ = _ := by rw [middle i hd,pathTerm]; simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem pulled_tri (hL : 2 < L) {R : Obs L} (hr : ∀ s, Commute R (W s)) :
    tri R = ∑ i, six (pathTerm R i) := by
  rw [tri_local hL hr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  split
  next hd => exact one_path R i hd
  rfl

theorem pulled_second (hL : 2 < L) {R : Obs L} (hr : ∀ s, Commute R (W s)) (a : Axis) :
    second (flat L) R (component L a) (component L a) =
      ∑ r, flat L * (1+arm (r,false) a) * pull R (r,false) a * (1+arm (r,false) a) * flat L := by
  rw [second_local hL hr]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [second,edgeField,pull]
  conv_lhs =>
    lhs; lhs; lhs; rhs; rw [ends_left]
  rw [ends_right]
  simp only [mul_assoc]

end Coupled
end Kitaev
