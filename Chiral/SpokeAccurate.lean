module

public import Chiral.SpokeTangent
public import Chiral.MetricAction

/-!
# Uniform errors for each spin bond and their sum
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

omit [DecidableEq d] [Fintype d] in
theorem branch_sum (C : Cell L → Op d) (p : ℝ → ℝ) :
    ∑ a, branch C a true p = 0 := by
  simp only [branch,make,← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [wavelet,← Finset.sum_smul,← Finset.mul_sum,ray_sum,mul_zero,zero_smul,
    Finset.sum_const_zero,smul_zero]

omit [Fintype d] [DecidableEq d] in
theorem side_sum (C : Cell L → Op d) (v : Bool → Family) :
    ∑ b, sideLeg (arm C v b) = 0 := by
  have hc : channelId 15 = true := rfl
  simp only [sideLeg,arm,hc,oddPart,Finset.sum_sub_distrib,← star_sum,← Finset.smul_sum,
    branch_sum,smul_zero,star_zero,sub_zero]

omit [DecidableEq d] in
/-- Sum the three matrices with a common axial part and a common root.
This identity only needs the two lowest modes of each ladder to agree. -/
theorem bond_sum_of_common (D : Axis → Ladder d) (a : Axis)
    (h₀ : ∀ b, D b 0 = D a 0) (h₁ : ∀ b, D b 1 = D a 1)
    (hs : ∑ b, sideLeg (D b) = 0) :
    ∑ b, bond0 (D b) = star0 (D a) := by
  calc
    _ = ∑ b, axis0 (D a) * (rootLeg (D a) + sideLeg (D b)) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [bond0,localTip,axis0,rootLeg,crest,h₀ b,h₁ b]
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,hs,add_zero,Finset.sum_const,
        Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,Matrix.mul_smul,star0]
      simp only [Axis,Fintype.card_fin,Nat.cast_ofNat]

omit [DecidableEq d] in
theorem bond_sum (C : Cell L → Op d) (v : Bool → Family) (a : Axis) :
    ∑ b, bond0 (arm C v b) = star0 (arm C v a) :=
  bond_sum_of_common (arm C v) a (fun b => common_mode C v a b 0 (by decide))
    (fun b => common_mode C v a b 1 (by decide)) (side_sum C v)

variable {G E : Axis → Op d} {D : Ladder d}

/-- All four errors hold in operator norm on the spin space. -/
structure Accurate (T R P A : Op d) (E : Axis → Op d) (a : Axis) (D : Ladder d) : Prop where
  frame : Moving radialChain T R P D
  center : ‖A-axis0 D‖ ≤ 1/10^9
  tip : ‖A*E a-localTip D‖ ≤ 3/10^9
  bond : ‖E a - bond0 D‖ ≤ 9/10^9
  all : ‖(∑ b, E b) - star0 D‖ ≤ 27/10^9

variable [Nonempty d]

theorem bond_error (h : StarSystem P T A E G) (hl : EdgeClifford E)
    (hc : ‖A-axis0 D‖ ≤ 1/10^9) (ht : ‖A*E a-localTip D‖ ≤ 3/10^9) :
    ‖E a - bond0 D‖ ≤ 9/10^9 := by
  have he : ‖E a‖ = 1 := CStarRing.norm_of_mem_unitary (Reflection.unit ⟨h.links _,hl.1 _⟩)
  have hx : ‖axis0 D‖ ≤ 2 := by
    have h₀ := norm_sub_le A (A-axis0 D)
    rw [sub_sub_cancel] at h₀
    exact h₀.trans ((add_le_add (norm_center h) hc).trans (by norm_num))
  have h₁ := mul_small hc (mul_unit (norm_center h) he.le)
  have h₂ := mul_small hx ht
  rw [sub_mul,← mul_assoc A A,h.center.sq,one_mul] at h₁
  rw [mul_sub] at h₂
  exact (norm_sub_le_of_le_add h₁ h₂).trans (by norm_num)

theorem accurate (hL : 10^430 ≤ L) (hu : Legs U) (hf : Silent i f)
    (h : Modes T R P (create U f i 2)) (hv : Balanced L v)
    (hs : StarSystem P T (arrow U f i) (linkAt U i) G) (a : Axis) :
    Accurate T R P (arrow U f i) (linkAt U i) a (arm (create U f i 2) v a) := by
  have hl := link_clifford hu (le_trans (by decide +kernel : 2 ≤ (10:ℕ)^430) hL) i
  have hb := fun b => bond_error hs hl (axis_error hL hu hf h hv b) (tip_error hL hu hf h hv b)
  refine ⟨arm_frame h hv a,axis_error hL hu hf h hv a,tip_error hL hu hf h hv a,hb a,?_⟩
  rw [← bond_sum,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hb b).trans
    (by norm_num [Axis]))

end Defect.Spokes
end Kitaev
