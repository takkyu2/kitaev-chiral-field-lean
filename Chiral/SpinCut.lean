module

public import Chiral.LowDivision

/-!
# High-energy subspace for spectral division, with no gap assumptions
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
variable {H K X Y R Z : Op d} {a b t w : ℝ} {n i : ℕ}

def above (t r : ℝ) := if t < r then (1:ℝ) else 0

def beyond (c : Chart H) (t : ℝ) := c.eval (above t)

theorem beyond_proj (c : Chart H) (t : ℝ) : IsStarProjection (beyond c t) := by
  refine ⟨?_,c.star_eval _⟩
  change beyond c t * beyond c t = _
  rw [beyond,c.mul_eval]
  apply c.eval_eq
  intro i
  unfold above
  split <;> norm_num

theorem beyond_eq (h : Kills H t X) (c : Chart H) : X * beyond c t = X :=
  h.eval c (fun _z hz => ite_eq_left hz)

theorem beyond_comm (c : Chart H) (t : ℝ) : Commute H (beyond c t) := by
  have hh : Commute (c.eval (fun z => z)) (beyond c t) := by
    rw [Commute,SemiconjBy,beyond,c.mul_eval,c.mul_eval]
    exact c.eval_eq (fun i => mul_comm _ _)
  rwa [c.eval_id] at hh

theorem beyond_floor (c : Chart H) (t : ℝ) :
    t • beyond c t ≤ H * beyond c t := by
  have hv : t • beyond c t ≤ c.eval (fun z => z) * beyond c t := by
    rw [beyond,c.scale_eval,c.mul_eval]
    apply c.eval_mono
    intro z
    unfold above
    split <;> simp; linarith
  rwa [c.eval_id] at hv

def aboveFirst (H : Op d) := H - E H 1 • (1:Op d)

theorem first_lower (hh : H.IsHermitian) : 0 ≤ aboveFirst H := by
  obtain ⟨F,hf⟩ := eigenbasis_exists hh
  have hv := hf.lower hh 0
  simpa [aboveFirst,cut,sub_nonneg] using hv

theorem beyond_cost (_hh : H.IsHermitian) (c : Chart H) {e : ℝ} (h : E H 1 + e ≤ t) :
    e • beyond c t ≤ aboveFirst H * beyond c t := by
  have hv := (smul_le_smul_of_nonneg_right h (beyond_proj c t).nonneg).trans (beyond_floor c t)
  rw [add_smul] at hv
  rw [aboveFirst,sub_mul,Matrix.smul_mul,one_mul]
  exact le_sub_iff_add_le'.mpr hv

end Shell
end Kitaev
