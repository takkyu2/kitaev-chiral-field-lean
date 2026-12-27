module

public import Chiral.FilterProfile

/-!
# Comparing the two real-time evolutions through a single commutator
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Frequency
open scoped MatrixOrder

open Topology
open MeasureTheory NormedSpace
variable {δ : Type} [Fintype δ] [DecidableEq δ] {A B X Y Z : Op δ}
variable {D E' : Frame δ} {t u v w c a b h g : ℝ} {r s n m : ℕ}

theorem blend_deriv (A B X : Op δ) (u t : ℝ) :
    HasDerivAt (fun s => evolve B (u-s) (evolve A s X))
      (Complex.I • evolve B (u-t) (bracket (A-B) (evolve A t X))) t := by
  let U := (-Complex.I) • B
  have he := (hasDerivAt_id' t).const_sub u
  have hu := (hasDerivAt_exp_smul_const (-U) (u-t)).scomp t he
  have hv := (hasDerivAt_exp_smul_const' U (u-t)).scomp t he
  have hh := (hu.mul (evolve_deriv A X t)).mul hv
  convert hh using 1
  · rfl
  simp only [Pi.mul_apply,Function.comp_apply,neg_one_smul]
  generalize evolve A t X = V
  change Complex.I • (exp ((u-t) • -U) * bracket (A-B) V * exp ((u-t) • U)) = _
  generalize exp ((u-t) • -U) = P
  generalize exp ((u-t) • U) = Q
  simp only [U,bracket,neg_smul,neg_neg,Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,
    neg_mul,smul_sub,mul_assoc,add_mul]
  module

theorem elapsed {s u : ℝ} (hs : s ∈ Set.uIcc 0 u) : |s| ≤ |u| := by
  rcases Set.mem_uIcc.mp hs with h|h
  · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
    exact h.2
  rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)]
  exact neg_le_neg h.1

theorem blend_bound (hb : B.IsHermitian)
    (h : ∀ s : ℝ, |s| ≤ |u| → ‖bracket (A-B) (evolve A s X)‖ ≤ c) :
    ‖evolve A u X-evolve B u X‖ ≤ c*|u| := by
  have hh := (convex_uIcc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => evolve B (u-s) (evolve A s X))
    (f' := fun s => Complex.I • evolve B (u-s) (bracket (A-B) (evolve A s X)))
    (C := c) (fun s _ => (blend_deriv A B X u s).hasDerivWithinAt)
    (fun s hs => by rw [norm_smul,Complex.norm_I,one_mul,evolve_norm hb]
                    exact h s (elapsed hs)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [sub_self,sub_zero,evolve,flow_zero,Real.norm_eq_abs] using hh

def LinearCost (A B X : Op δ) (c : ℝ) (n : ℕ) :=
  ∀ u : ℝ, ‖bracket (A-B) (evolve A u X)‖ ≤ c+c*|u|^n

theorem LinearCost.flow (hc : LinearCost A B X c n) (hb : B.IsHermitian)
    (hn : 0 ≤ c) (h : |t| ≤ |u|) :
    ‖evolve A t X-evolve B t X‖ ≤ c*|u|^1+c*|u|^(n+1) := by
  apply le_trans (b := (c+c*|u|^n)*|t|)
  · apply blend_bound hb
    exact fun s hs => (hc s).trans (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs.trans h) n) hn) c)
  rw [pow_one,pow_succ,← mul_assoc c,← add_mul]
  gcongr

end PlaneSpin
end Kitaev
