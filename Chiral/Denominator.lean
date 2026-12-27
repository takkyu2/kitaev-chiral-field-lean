module

public import Chiral.PulledInverse

/-!
# The exact spin energy denominator for the uniform field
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

theorem arm_foot (i : Site L) (a : Axis) :
    pair (bond L (foot i a) a) a = arm i a := by
  obtain ⟨r,u⟩ := i
  cases u
  · exact pair_A _ _
  exact pair_B _ _

theorem arm_away (i : Site L) (a b : Axis) {r : Cell L} (hn : r ≠ foot i b) :
    Commute (σ i a) (pair (bond L r b) b) := by
  have h₁ : i ≠ (r,false) := by
    rintro rfl
    exact hn rfl
  have h₂ : i ≠ (r+offset L b,true) := by
    rintro rfl
    exact hn (add_sub_cancel_right r _).symm
  exact (σ_commute h₁ _ _).mul_right (σ_commute h₂ _ _)

theorem pull_pair (i : Site L) (a b : Axis) (r : Cell L) :
    pull (pair (bond L r b) b) i a =
    pair (bond L r b) b - if r = foot i b then (if b = a then 0 else (2:ℝ) • arm i b) else 0 := by
  by_cases hr : r = foot i b
  · rw [hr,arm_foot,ite_eq_left rfl,pull]
    by_cases hb : b = a
    · rw [ite_eq_left hb,sub_zero,hb,arm,← mul_assoc,σ_sq,one_mul,
        (σ_commute (nbr_ne _ _) _ _).eq]
    rw [ite_eq_right hb,mul_assoc,arm_flip i hb,mul_neg,← mul_assoc,σ_sq,one_mul,two_smul]
    abel
  rw [ite_eq_right hr,sub_zero,pull,(arm_away i a b hr).eq,mul_assoc,σ_sq,mul_one]

theorem pull_stripe (i : Site L) (a b : Axis) :
    pull (stripe L b) i a = stripe L b + if b = a then 0 else (2:ℝ) • arm i b := by
  have he : pull (stripe L b) i a = -∑ r, pull (pair (bond L r b) b) i a := by
    simp only [pull,stripe,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul]
  rw [he]
  simp only [pull_pair,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,stripe,neg_sub]
  abel

def defect (K : Triple) (i : Site L) (a : Axis) :=
  ∑ b, if b = a then 0 else (2*K b) • arm i b

theorem pull_static (i : Site L) (a : Axis) (K : Triple) (e : ℝ) :
    pull (spinH K 0 0 0 L - e • (1:Obs L)) i a =
      spinH K 0 0 0 L - e • (1:Obs L) + defect K i a := by
  rw [spin_stripes,zero_smul,sub_zero,pull_dress,dress_sub,dress_smul,dress_one (σ_unitary _ _)]
  simp only [dress_add,dress_smul,← pull_dress,pull_stripe,smul_add]
  have ht (b : Axis) : K b • (if b = a then (0:Obs L) else (2:ℝ) • arm i b) =
      if b = a then 0 else (2*K b) • arm i b := by
    split
    · rw [smul_zero]
    rw [smul_smul,mul_comm]
  simp only [ht,defect,Fin.sum_univ_three]
  abel

theorem actual_denominator (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (he : e ≤ E (total L x y J h 0) 3) (i : Site L) (a : Axis) :
    let T := offsetH L x y 0 e + defect (exchange x y) i a
    let G := pull (ray L x y 0 e) i a
    Commute G (flat L) ∧ Commute T (flat L) ∧
    T * G * flat L = flat L ∧ G * T * flat L = flat L ∧
    (2*barrier) • flat L ≤ flat L * T * flat L ∧ 0 ≤ G ∧ ‖G‖ ≤ 400000 := by
  have hm : |(0:ℝ)| ≤ maxMass 80 := by rw [abs_zero]; exact (maxMass_pos _).le
  have ht := pull_properties hL hl hx hy hm (threshold hL hl hx hy hm he) i a
  simpa only [offsetH,exactH,pull_static] using ht

end Coupled
end Kitaev
