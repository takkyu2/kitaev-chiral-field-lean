module

public import Chiral.SpokeFrame
public import Chiral.SpokeTips

/-!
# Comparison with the untruncated common and transverse packets
-/

@[expose] public section
noncomputable section

open Matrix hiding gram scalar
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Defect.Spokes
open Grid Wick Majorana Bath Bath.Col
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {a b c : Axis} {p q : ℝ → ℝ}

variable {d : Type} [Fintype d] [DecidableEq d]
variable {M : Submodule ℂ (Op d)} {A B P H J X Y R T : Op d}

variable {U : Site L → Op d} {i : Site L} {f : Site L → ℝ}
variable {C : Cell L → Op d} {s : Bool}

variable {v : Bool → Family} {x y z : Col}

theorem anchor (h : Modes T R P C) (hv : Balanced L v) (a : Axis) :
    ‖make C 1 - arm C v a 0‖ ≤ 1 / 10^10 := by
  have hs : Bath.scalar (radialChain false).first = 1 := by
    change (base:ℝ) / base = 1
    exact div_self base_pos.ne'
  have hx := (hv false).first
  rw [hs,one_smul] at hx
  have he := (norm_branch h a _ _).trans hx
  rw [branch_sub,first_branch] at he
  exact he

theorem side_error (h : Modes T R P C) (hv : Balanced L v) (a : Axis) :
    ‖oddPart (branch C a true 1) - sideLeg (arm C v a)‖ ≤ 2 / 10^10 := by
  have he := (norm_branch h a _ _).trans (hv true).first
  rw [branch_sub,branch_real] at he
  exact (odd_error he).trans_eq (by norm_num)

theorem action_anchor (h : Modes T R P C) (hv : Balanced L v) (a : Axis) :
    ‖(6:ℝ) • branch C a false id - action T (arm C v a 0)‖ ≤ 6 / 10^10 := by
  have hs : Bath.scalar (radialChain false).first = 1 := by
    change (base:ℝ) / base = 1
    exact div_self base_pos.ne'
  have hx := (hv false).first
  rw [hs,one_smul] at hx
  have he := (branch_rate h a _ _).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 6))
  have hn : raise 1 = (6:ℝ) • (id : ℝ → ℝ) := by funext t; simp [raise]
  rw [branch_sub,map_sub,branch_action h,hn,branch_real] at he
  exact he.trans_eq (by ring)

omit [Fintype d] [DecidableEq d] in
theorem crest_eq (D : Ladder d) :
    crest D = (6:ℝ)⁻¹ • transfer radialChain D 0 := by
  have hz : Bath.scalar (stepC radialChain 0) = 0 := by
    change Bath.scalar 0 = 0
    simp [Bath.scalar]
  rw [transfer,hz,zero_smul,add_zero]
  rfl

theorem crest_error (h : Modes T R P C) (hv : Balanced L v) (a : Axis) :
    ‖branch C a false id - crest (arm C v a)‖ ≤ 5 / 10^10 := by
  have hc := action_anchor h hv a
  have ht := (arm_frame h hv a).approx 0 (by decide)
  have hz := (norm_sub_le ((6:ℝ) • branch C a false id - action T (arm C v a 0))
    (transfer radialChain (arm C v a) 0 - action T (arm C v a 0))).trans
    (add_le_add hc ((norm_sub_rev _ _).le.trans ht))
  rw [sub_sub_sub_cancel_right] at hz
  rw [crest_eq]
  let X := branch C a false (id : ℝ → ℝ)
  have hu : X = (6:ℝ)⁻¹ • ((6:ℝ) • X) := (inv_smul_smul₀ (by norm_num) _).symm
  change ‖X - _‖ ≤ _
  rw [hu,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6⁻¹)]
  refine (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 6⁻¹)).trans ?_
  norm_num

end Defect.Spokes
end Kitaev
