module

public import Chiral.CommonArm
public import Chiral.PlaneRadial

/-!
# Exact radial reduction of contractions involving different arms
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Paths Majorana Wick Coupled Patch FluxBound Frequency Bath Filter Topology
open scoped MatrixOrder

namespace Plane

abbrev Weight (L : ℕ) := Cell L → ℂ

def dot (j : ℕ) (u v : Weight L) :=
  (∑ k : Cell L, trim k ((energyFrac k:ℂ)^j * (star (u k) * v k))) / (L:ℂ)^2

def Mirrored (u : Weight L) := ∀ k, u (-k) = star (u k)

variable {u v : Weight L}
theorem mirror_one (L : ℕ) [NeZero L] : Mirrored (1:Weight L) := by
  intro k
  simp

theorem mirror_arm (L : ℕ) [NeZero L] (a : Axis) : Mirrored (armVector (L := L) a) := arm_neg a

theorem dot_symm (j : ℕ) (hu : Mirrored u) (hv : Mirrored v) : dot j u v = dot j v u := by
  rw [dot,dot,← Equiv.sum_comp (Equiv.neg (Cell L))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hn : energyFrac (-k) = energyFrac k := congrArg (· / 3) (rho_neg k)
  simp only [Equiv.neg_apply,hu k,hv k,star_star,hn,trim,amplitude_neg,ne_eq,star_eq_zero,
    mul_comm (u k)]

theorem dot_self (L : ℕ) [NeZero L] (j : ℕ) :
    dot j (1:Weight L) 1 = (covered L j:ℂ) := by
  simp [dot,trim,covered,meanCell,apply_ite Complex.ofReal]

theorem dot_arms (u : Weight L) (j : ℕ) :
    ∑ a, dot j u (armVector a) = 3 * dot (j+1) u 1 := by
  simp only [dot,← Finset.sum_div,← mul_div_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : amplitude k = 0
  · simp [trim,hk]
  simp only [trim,hk,ne_eq,not_false_eq_true,ite_true,← Finset.mul_sum,
    arm_sum,Pi.one_apply,pow_succ]
  ring

theorem dot_rebase (L : ℕ) [NeZero L] (j : ℕ) (a : Axis) :
    dot j (1:Weight L) (armVector a) = dot j (1:Weight L) weightV := by
  rw [dot,dot]
  symm
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change trim (rebase a k) ((energyFrac (rebase a k):ℂ)^j *
    (star ((1:Weight L) (rebase a k)) * armVector a k)) = _
  simp only [trim,frac_base,nonzero_base,Pi.one_apply]

theorem dot_one_arm (L : ℕ) [NeZero L] (j : ℕ) (a : Axis) :
    dot j (1:Weight L) (armVector a) = (covered L (j+1):ℂ) := by
  have hh := dot_arms (1:Weight L) j
  simp only [dot_rebase,dot_self,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [dot_rebase]
  exact mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) hh

theorem dot_diagonal (L : ℕ) [NeZero L] (j : ℕ) (a : Axis) :
    dot j (armVector (L := L) a) (armVector a) = (covered L j:ℂ) := by
  rw [← dot_self,dot,dot]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : amplitude k = 0
  · simp [trim,hk]
  have hh := unit_cancel ((nonzero_base a k).mpr hk)
  simp only [armVector,weightV,star_star,mul_comm (unitPhase _),hh,Pi.one_apply,star_one,
    one_mul]

end Plane

end Defect
end Kitaev
