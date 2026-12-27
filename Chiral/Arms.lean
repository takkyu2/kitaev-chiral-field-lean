module

public import Chiral.Microscopic

/-!
# Sum of Pauli commutators at the two endpoints of a bond
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Paths

variable {L : ℕ} [NeZero L]

def stripe (L : ℕ) [NeZero L] (a : Axis) : Obs L :=
  -(∑ r : Cell L, pair (bond L r a) a)

def turnSum (L : ℕ) [NeZero L] (a : Axis) : Obs L :=
  ∑ i : Site L, tripleSpin i a

theorem arms_diff (hL : 2 ≤ L) (i : Site L) (a : Axis) :
    arm i a * arm i (a+1) - arm i (a+1) * arm i a =
    (2 * Complex.I) • tripleSpin i a := by
  have he := congrArg star (arm_product i a)
  have ht : star (tripleSpin i a) = tripleSpin i a := (triple_reflect hL i a).herm.eq
  have ha (b : Axis) : star (arm i b) = arm i b := (arm_reflect _ _).herm.eq
  rw [star_mul,ha,ha,star_smul,ht,Complex.star_def,Complex.conj_I] at he
  rw [he,arm_product,neg_smul,sub_neg_eq_add,two_mul,add_smul]

theorem pair_A (r : Cell L) (a : Axis) :
    pair (bond L r a) a = arm (r,false) a := rfl

theorem pair_B (r : Cell L) (a : Axis) :
    pair (bond L (r-offset L a) a) a = arm (r,true) a := by
  change sa (r-offset L a) a * sb (r-offset L a+offset L a) a =
    sb r a * sa (r-offset L a) a
  rw [sub_add_cancel,(sa_sb _ _ _ _).eq]

theorem pair_apart {r s : Cell L} {a b : Axis}
    (h : s ≠ r) (h' : s ≠ r + offset L a - offset L b) :
    Commute (pair (bond L r a) a) (pair (bond L s b) b) := by
  have hn : r + offset L a ≠ s + offset L b :=
    fun he => h' (eq_sub_iff_add_eq.mpr he.symm)
  change Commute (sa r a * sb (r+offset L a) a) (sa s b * sb (s+offset L b) b)
  exact ((σ_commute (by simp [h.symm] :
    (r,false) ≠ (s,false)) a b).mul_right (sa_sb _ _ _ _)).mul_left
    ((sa_sb _ _ _ _).symm.mul_right (σ_commute (by simp [hn] :
      (r+offset L a,true) ≠ (s+offset L b,true)) a b))

theorem pair_diff (hL : 2 ≤ L) (r s : Cell L) (a : Axis) :
    pair (bond L r a) a * pair (bond L s (a+1)) (a+1) -
    pair (bond L s (a+1)) (a+1) * pair (bond L r a) a =
    (if s = r then (2 * Complex.I) • tripleSpin (r,false) a else 0) +
    (if s = r+offset L a-offset L (a+1) then
      (2 * Complex.I) • tripleSpin (r+offset L a,true) a else 0) := by
  by_cases he : s = r
  · subst s
    have hn : r ≠ r + offset L a - offset L (a+1) := by
      intro h
      have hx := eq_sub_iff_add_eq.mp h
      have hd : a+1 = a := nbr_inj hL (r,false) (Prod.ext hx rfl)
      fin_cases a <;> contradiction
    rw [ite_eq_left rfl,ite_eq_right hn,add_zero,pair_A,pair_A,arms_diff hL]
  rw [ite_eq_right he,zero_add]
  split
  next hb =>
    subst s
    have h := pair_B (r+offset L a) a
    rw [add_sub_cancel_right] at h
    rw [pair_B,h,arms_diff hL]
  next hb => exact sub_eq_zero.mpr (pair_apart he hb).eq

theorem stripe_diff (hL : 2 ≤ L) (a : Axis) :
    stripe L a * stripe L (a+1) - stripe L (a+1) * stripe L a =
    (2 * Complex.I) • turnSum L a := by
  have hu (r : Cell L) :
      pair (bond L r a) a * (∑ s : Cell L, pair (bond L s (a+1)) (a+1)) -
      (∑ s : Cell L, pair (bond L s (a+1)) (a+1)) * pair (bond L r a) a =
      (2 * Complex.I) • (tripleSpin (r,false) a + tripleSpin (r+offset L a,true) a) := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    simp [pair_diff hL,Finset.sum_add_distrib,smul_add]
  rw [stripe,stripe,neg_mul_neg,neg_mul_neg,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [hu,← Finset.smul_sum,Finset.sum_add_distrib]
  have hh := Equiv.sum_comp (Equiv.addRight (offset L a)) (fun r => tripleSpin (r,true) a)
  rw [turnSum,Fintype.sum_prod_type (fun i : Site L => tripleSpin i a)]
  simp only [Equiv.coe_addRight] at hh
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,hh,add_comm]

theorem chirality_turn (L : ℕ) [NeZero L] :
    chirality L = turnSum L 0 + turnSum L 1 + turnSum L 2 := by
  rw [chirality,Finset.sum_comm,Fin.sum_univ_three]
  rfl

end Paths
end Kitaev
