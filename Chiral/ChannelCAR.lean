module

public import Chiral.ChannelMeasure

/-!
# Disjoint cyclic channels with the exact spin pairing and energy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev
namespace Defect
open Grid
variable {L : ℕ} [NeZero L]

open Wick Majorana
open scoped MatrixOrder
namespace Bath

variable {d : Type} [Fintype d] [DecidableEq d]
variable {U : Site L → Op d} {f : Site L → ℝ} {i : Site L} {a : Axis}

theorem pair_exact (L : ℕ) [NeZero L] (s u : Bool) (p q : ℝ → ℝ) :
    pairing (L := L) (source s p) (source u q) =
      if s = u then (product L s p q:ℂ) else 0 := by
  let F (k : Cell L) := trim k (star (source s p k)*source u q k)
  let G (k : Cell L) := (((p (energyFrac k) * q (energyFrac k) * mass s k):ℝ):ℂ)
  have he (k : Cell L) :
      ∑ a, F (rebase a k) = if s = u then 3*G k else 0 := by
    let z := (p (energyFrac k):ℂ) * (q (energyFrac k):ℂ)
    have h (a : Axis) : F (rebase a k) = z * trim (rebase a k)
        (star (channel s (rebase a k))*channel u (rebase a k)) := by
      simp only [F,z,trim,source,star_mul,Complex.star_def,Complex.conj_ofReal,frac_base]
      split <;> ring
    simp_rw [h,← Finset.mul_sum,channel_sum]
    split
    · simp only [G,z,Complex.ofReal_mul]; ring
    · ring
  have ha (a : Axis) : ∑ k, F (rebase a k) = ∑ k, F k :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (rebase_invol a)) F
  have hv := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => he k
  rw [Finset.sum_comm] at hv
  simp only [ha,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hv
  change (∑ k, F k) / (L:ℂ)^2 = _
  by_cases hs : s = u
  · simp only [hs,ite_true,← Finset.mul_sum] at hv
    rw [mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) hv,ite_eq_left hs]
    simp [product,meanCell,G]
  simp only [hs,ite_false,Finset.sum_const_zero] at hv
  rw [(mul_eq_zero.mp hv).resolve_left (by norm_num),zero_div,ite_eq_right hs]

def lift (C : Cell L → Op d) (s : Bool) (p : ℝ → ℝ) := make C (source s p)

variable {T R P : Op d} {C : Cell L → Op d}

theorem Modes.car_lift (h : Modes T R P C) (s u : Bool) (p q : ℝ → ℝ) :
    anti (star (lift C s p)) (lift C u q) = if s = u then
      (product L s p q:ℂ) • (1:Op d) else 0 := by
  rw [lift,lift,h.car_make,pair_exact]
  split
  · rfl
  · rw [zero_smul]

theorem Modes.skew_lift (h : Modes T R P C) (s u : Bool) (p q : ℝ → ℝ) :
    anti (lift C s p) (lift C u q) = 0 := h.skew_make _ _

def raise (p : ℝ → ℝ) (t : ℝ) := 6*t*p t

theorem Modes.evolve_lift (h : Modes T R P C) (s : Bool) (p : ℝ → ℝ) :
    action T (lift C s p) = lift C s (raise p) := by
  rw [lift,h.action_make,lift]
  congr 1
  funext k
  simp only [source,raise,energy_frac,Complex.ofReal_mul]
  ring

omit [Fintype d] [DecidableEq d] in
theorem lift_sub (C : Cell L → Op d) (s : Bool) (p q : ℝ → ℝ) :
    lift C s (p-q) = lift C s p - lift C s q := by
  simp only [lift,make,source,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sub_smul,
    Finset.sum_sub_distrib,smul_sub]

omit [Fintype d] [DecidableEq d] in
theorem lift_add (C : Cell L → Op d) (s : Bool) (p q : ℝ → ℝ) :
    lift C s (p+q) = lift C s p + lift C s q := by
  simp only [lift,make,source,Pi.add_apply,Complex.ofReal_add,add_mul,add_smul,
    Finset.sum_add_distrib,smul_add]

omit [Fintype d] [DecidableEq d] in
theorem lift_real (C : Cell L → Op d) (s : Bool) (p : ℝ → ℝ) (x : ℝ) :
    lift C s (x • p) = x • lift C s p := by
  simp only [lift,make,source,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,
    ← Complex.coe_smul,Finset.smul_sum,smul_smul]
  simp only [mul_left_comm (x:ℂ)]

end Bath

end Defect
end Kitaev
