module

public import Chiral.SpokeEmpty
public import Chiral.ColumnKet

/-!
# Projection rule for words on distinct rays in the physical vacuum
-/

@[expose] public section
noncomputable section

open Matrix hiding gram
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Filter Grid Wick Majorana Bath Bath.Col
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family} {x y z : Col}

def arm (C : Cell L → Op d) (v : Bool → Family) (a : Axis) (n : ℕ) :=
  branch C a (channelId n) (v (channelId n) (depth n))

omit [Fintype d] [DecidableEq d] in
/-- Below the first transverse index the packet does not depend on the bond.
Reduce the scalar ray before applying the map into spin operators. -/
theorem common_mode (C : Cell L → Op d) (v : Bool → Family) (a b : Axis)
    (n : ℕ) (hn : n < 15) : arm C v b n = arm C v a n := by
  have hc : channelId n = false := by simp [channelId,hn]
  simp only [arm,hc,branch]
  apply congrArg (make C)
  funext k
  simp only [wavelet,ray,Bool.false_eq_true,ite_false]

omit [DecidableEq d] [Fintype d] in
theorem spare_add (C : Cell L → Op d) (a b : Axis) (p : ℝ → ℝ) :
    make C (spare a b p) = branch C b true p + (2:ℝ)⁻¹ • branch C a true p := by
  simp only [spare,branch,make,add_smul,Finset.sum_add_distrib,smul_add,mul_smul,
    ← Finset.smul_sum,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [smul_comm (L:ℂ)⁻¹]

theorem ray_adjoint (h : X*R ∈ emptyRay C a b) (p : ℝ → ℝ) :
    star (branch C b true p)*X*R =
      ((-2:ℝ)⁻¹ • (star (branch C a true p)*X))*R := by
  have hh : star (make C (spare a b p))*(X*R) = 0 := mem_iff.mp h p
  rw [spare_add,star_add,star_smul,star_trivial ((2:ℝ)⁻¹),add_mul,Matrix.smul_mul] at hh
  rw [mul_assoc,eq_neg_of_add_eq_zero_left hh,Matrix.smul_mul,mul_assoc,inv_neg,neg_smul]

theorem empty_realize (hm : Modes T R P C) (hab : a ≠ b) (v : Bool → Family) (x : Col) :
    Preserves (emptyRay C a b) (realize (arm C v a) x) := by
  induction x with
  | v k => exact (Preserves.one _).real _
  | br i l r il ir => exact il.add ((empty_branch hm hab _ _).mul ir)

def turn (n : ℕ) : ℤ := if channelId n then -2 else 1

theorem project_left (hr : State R) (h : X*R ∈ emptyRay C a b)
    (v : Bool → Family) (n : ℕ) (Y : Op d) :
    gram R 1 X (arm C v b n * Y) =
      (turn n:ℝ)⁻¹ * gram R 1 (star (arm C v a n) * X) Y := by
  rw [gram_symm hr (star_one _),gr_adj,gram_symm hr (star_one _) Y]
  by_cases hn : channelId n = true
  · simp only [arm,hn,turn,ite_true,Int.cast_neg,Int.cast_ofNat]
    rw [gr_left hr (star_one _) (ray_adjoint h _),gram_real]
  have he := common_mode C v a b n (by simpa [channelId] using hn)
  rw [he,turn,ite_eq_right hn,Int.cast_one,inv_one,one_mul]

end Defect.Spokes
end Kitaev
