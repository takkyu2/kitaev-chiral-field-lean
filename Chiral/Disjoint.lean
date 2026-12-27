module

public import Chiral.SpinCenter

/-!
# Disjoint support directly from the microscopic Pauli generators
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Pauli
open Frequency
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C : Op (Spin ι)}

def swap (i : Index ι) (A : Op (Spin ι)) := gen i * A * gen i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem dual_dual (i : Index ι) : dual (dual i) = i := by simp [dual]

theorem swap_preserves (i : Index ι) {j : Index ι} (h : Commute A (gen j)) :
    Commute (swap i A) (gen j) := by
  have hu := symp i j
  simpa only [bit_pair,cross_zero,swap] using (hu.mul_left_comm h).mul_left hu

theorem swap_sum (i : Index ι) (A : Op (Spin ι)) : Commute (A+swap i A) (gen i) := by
  change _ * _ = _ * _
  rw [swap,add_mul,mul_add,mul_assoc _ (gen i),(reflect i).sq,mul_one,← mul_assoc (gen i),
    ← mul_assoc (gen i),(reflect i).sq,one_mul,add_comm]

theorem swap_diff (i : Index ι) (A : Op (Spin ι)) : Cross (A-swap i A) (gen i) 1 := by
  rw [cross_one,swap,sub_mul,mul_sub,mul_assoc _ (gen i),(reflect i).sq,mul_one,
    ← mul_assoc (gen i),← mul_assoc (gen i),(reflect i).sq,one_mul,neg_sub]

theorem disjoint (S : Finset (Index ι))
    (hA : ∀ i, i ∉ S → Commute A (gen i))
    (hB : ∀ i ∈ S, Commute B (gen (dual i))) : Commute A B := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨c,rfl⟩ := commutant (fun i => hA i (by simp))
    exact (Commute.one_left _).smul_left c
  | @insert i S _ ih =>
    have hb := hB i (by simp)
    have hb' (j) (hj : j ∈ S) := hB j (Finset.mem_insert_of_mem hj)
    have hc (j) (hj : j ∉ S) (hn : i ≠ j) := hA j (by simp [hj,Ne.symm hn])
    have hp : Commute (A+swap i A) B := by
      apply ih _ hb'
      intro j hj
      by_cases he : i = j
      · subst j
        exact swap_sum _ _
      exact (hc j hj he).add_left (swap_preserves i (hc j hj he))
    have hm : Commute (gen (dual i)*(A-swap i A)) B := by
      apply ih _ hb'
      intro j hj
      by_cases he : i = j
      · subst j
        simpa only [dual_dual,δ_self,bit_pair,cross_zero] using
          (symp (dual i) i).mul_left (swap_diff i A)
      have hu : Commute (gen (dual i)) (gen j) := by
        simpa only [dual_dual,δ,ite_eq_right he,cross_zero] using symp (dual i) j
      exact hu.mul_left ((hc j hj he).sub_left (swap_preserves i (hc j hj he)))
    have ht := hb.symm.mul_left hm
    rw [← mul_assoc,(reflect _).sq,one_mul] at ht
    have he := (hp.add_left ht).smul_left (2:ℝ)⁻¹
    rwa [show (A+swap i A) + (A-swap i A) = (2:ℝ) • A by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at he

end Pauli
end Kitaev
