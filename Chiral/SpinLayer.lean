module

public import Chiral.Layers

/-!
# Interaction norm of the microscopic field, exchange and chirality terms
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Propagation
open Frequency Pauli Paths
variable {L : ℕ} [NeZero L] {i k : Site L} {p q : Cell L} {r s : ℕ} {A B V : Obs L}

omit [NeZero L] in
theorem offset_rad (p : Cell L) (a : Axis) : rad p (p+offset L a) ≤ 1 := by
  fin_cases a
  · exact rad_step p false
  · exact rad_step p true
  change rad p (p+0) ≤ 1
  simp

omit [NeZero L] in
theorem neighbor_rad (i : Site L) (a : Axis) : rad i.1 (nbr i a).1 ≤ 1 := by
  unfold nbr
  split
  · rw [rad_symm]
    simpa using offset_rad (i.1-offset L a) a
  exact offset_rad _ _

theorem pair_piece (p : Cell L) (a b : Axis) :
    Piece (p,false) 1 (pair (bond L p a) b) 1 := by
  have ha : Piece (p,false) 1 (σ (bond L p a).1 b) 1 := Piece.single _ _ (by simp [bond])
  exact (ha.mul (Piece.single _ _ (offset_rad p a))).mono (by norm_num)

theorem triple_piece (p : Cell L) (b : Bool) (a : Axis) :
    Piece (p,false) 1 (tripleSpin (p,b) a) 1 := by
  have ha : Piece (p,false) 1 (σ (nbr (p,b) a) a) 1 := Piece.single (nbr (p,b) a) a (neighbor_rad (p,b) a)
  exact ((ha.mul (Piece.single (p,b) (a+2) (by simp))).mul
    (Piece.single (nbr (p,b) (a+1)) (a+1) (neighbor_rad (p,b) (a+1)))).mono (by norm_num)

def strength (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :=
  (∑ a, |K a|) + |J| * 9 + 2 * (∑ a, |h a|) + |κ| * 6

theorem center_piece (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) (p : Cell L) :
    Piece (p,false) 1 (center K J h κ p) (strength K J h κ) := by
  have hk := (Piece.sum (fun a => (pair_piece p a a).scale (K a))).neg
  have hj := (Piece.sum (fun a => Piece.sum (pair_piece p a))).scale J
  have hh := Piece.sum fun b => Piece.sum fun a =>
    (Piece.single (i := (p,false)) (r := 1) (p,b) a (by simp)).scale (h a)
  have hc := (Piece.sum (fun b => Piece.sum (triple_piece p b))).scale κ
  apply (((hk.add hj).sub hh).sub hc).mono
  simp [strength,Axis,nsmul_eq_mul]
  norm_num

theorem spin_layer (L : ℕ) [NeZero L] (K : Triple) (J : ℝ) (h : Triple) (κ : ℝ) :
    Layer (spinH K J h κ L) 1 (strength K J h κ) := by
  refine ⟨center K J h κ,?_,center_piece _ _ _ _⟩
  simp only [spinH,H,chirality,center,Site,Fintype.sum_prod_type,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.smul_sum]

def perturbStrength (J : ℝ) (h : Triple) := 12*|J| + 2 * (∑ a, |h a|)

theorem perturb_layer (L : ℕ) [NeZero L] (J : ℝ) (h : Triple) :
    Layer (Coupled.perturb L J h) 1 (perturbStrength J h) := by
  have hs := spin_layer L (fun _ => J) J h 0
  have he : absorb (fun _ => J) J = 0 := by funext i; simp [absorb]
  rw [spinH_split,he] at hs
  have hx : strength (fun _ => J) J h 0 = perturbStrength J h := by
    simp [strength,perturbStrength,Axis,nsmul_eq_mul]; ring
  simpa [hx,spinH,H,Coupled.perturb] using hs

end Propagation
end Kitaev
