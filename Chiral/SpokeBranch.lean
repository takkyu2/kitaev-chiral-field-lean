module

public import Chiral.SpokeGram

/-!
# Actions and endpoint reconstruction in the radial variables
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Grid Wick Majorana Bath
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family}

theorem branch_action (hm : Modes T R P C) (a : Axis) (s : Bool) (p : ℝ → ℝ) :
    action T (branch C a s p) = branch C a s (raise p) := by
  rw [branch,branch,hm.action_make]
  congr 1
  funext k
  simp only [wavelet,raise,energy_frac,Complex.ofReal_mul]
  ring

omit [Fintype d] [DecidableEq d] in
theorem branch_sub (C : Cell L → Op d) (a : Axis) (s : Bool) (p q : ℝ → ℝ) :
    branch C a s (p-q) = branch C a s p - branch C a s q := by
  simp only [branch,make,wavelet,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sub_smul,
    Finset.sum_sub_distrib,smul_sub]

omit [Fintype d] [DecidableEq d] in
theorem branch_add (C : Cell L → Op d) (a : Axis) (s : Bool) (p q : ℝ → ℝ) :
    branch C a s (p+q) = branch C a s p + branch C a s q := by
  simp only [branch,make,wavelet,Pi.add_apply,Complex.ofReal_add,add_mul,add_smul,
    Finset.sum_add_distrib,smul_add]

omit [Fintype d] [DecidableEq d] in
theorem branch_real (C : Cell L → Op d) (a : Axis) (s : Bool) (p : ℝ → ℝ) (c : ℝ) :
    branch C a s (c • p) = c • branch C a s p := by
  simp only [branch,make,wavelet,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,
    ← Complex.coe_smul,Finset.smul_sum,smul_smul]
  simp only [mul_left_comm (c:ℂ)]

omit [DecidableEq d] [Fintype d] in
theorem first_branch (C : Cell L → Op d) (a : Axis) : branch C a false 1 = make C 1 := by
  rw [branch]
  congr 1
  funext k
  simp [wavelet,ray]

omit [DecidableEq d] [Fintype d] in
theorem ray_branch (C : Cell L → Op d) (a : Axis) :
    branch C a false id + branch C a true 1 = make C (armVector a) := by
  rw [branch,branch,make,make,make,← smul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← add_smul]
  simp [wavelet,ray]

end Defect.Spokes
end Kitaev
