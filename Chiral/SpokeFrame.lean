module

public import Chiral.SpokeJacobi
public import Chiral.SpokeBranch
public import Chiral.SpokeProjection

/-!
# The same radial Jacobi system for all three physical edges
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

theorem arm_car (h : Modes T R P C) (hv : Balanced L v) (a : Axis) {j l : ℕ}
    (hi : j < 30) (hj : l < 30) :
    anti (star (arm C v a j)) (arm C v a l) = if j = l then 1 else 0 := by
  rw [arm,arm,branch_car h]
  split
  next hs =>
    rw [hs,(hv _).ortho _ (depth_lt hi) _ (depth_lt hj)]
    simp [label_inj hs]
  next hs =>
    exact (ite_eq_right (show j ≠ l from fun h => hs (congrArg channelId h))).symm

omit [Fintype d] [DecidableEq d] in
theorem arm_transfer (C : Cell L → Op d) (q : Bool → Family) (a : Axis) {i : ℕ}
    (hi : Bath.interior i = true) :
    transfer radialChain (arm C q a) i = branch C a (channelId i)
      ((radialChain (channelId i)).applyRow (q (channelId i)) (depth i)) := by
  simp only [Bath.interior,decide_eq_true_eq] at hi
  have hp : channelId (i+1) = channelId i := by
    simp only [channelId,decide_eq_decide]; omega
  have hn : depth (i+1) = depth i + 1 := by unfold depth; split <;> split <;> omega
  simp only [transfer,arm,stepA,stepB,stepC,Chain.applyRow,branch_add,branch_real,hp,hn]
  by_cases hz : i = 15
  · subst i
    have he : (radialChain (channelId 15)).γ (depth 15) = 0 := by rfl
    simp only [he,Bath.scalar,Int.cast_zero,zero_div,zero_smul]
  have he : channelId (i-1) = channelId i := by
    simp only [channelId,decide_eq_decide]; omega
  have hm : depth (i-1) = depth i - 1 := by unfold depth; split <;> split <;> omega
  rw [he,hm]

theorem branch_rate (h : Modes T R P C) (a : Axis) (s : Bool) (p : ℝ → ℝ) :
    ‖action T (branch C a s p)‖ ≤ 6 * size L (.radial s) p := by
  rw [branch_action h]
  exact (norm_branch h _ _ _).trans (raise_bound _ _ _)

theorem arm_frame (h : Modes T R P C) (hv : Balanced L v) (a : Axis) :
    Moving radialChain T R P (arm C v a) where
  mixed _ hi _ hj := arm_car h hv a hi hj
  skew _ _ := h.skew_make _ _
  vacuum _ := h.vac_make _
  sector _ := h.fixed_make _
  norm n hn := (norm_branch h a _ _).trans_eq ((hv _).ortho.size_eq (depth_lt hn))
  rate n hn := (branch_rate h a _ _).trans_eq (by rw [(hv _).ortho.size_eq (depth_lt hn),mul_one])
  approx n hn := by
    have hd : depth n < 14 := by
      simp only [Bath.interior,decide_eq_true_eq] at hn
      unfold depth
      split <;> omega
    rw [arm_transfer C v a hn,arm,branch_action h,← branch_sub]
    exact (norm_branch h _ _ _).trans ((hv _).action _ hd)

end Defect.Spokes
end Kitaev
