module

public import Chiral.RibbonDecay

/-!
# A common bound for the forward error, leakage, and reverse error
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Ribbon
open Filter Topology
open scoped MatrixOrder


variable {t B g : ℝ} {n : ℕ}

def estimate (t : ℝ) (n : ℕ) := 32 * (((n:ℝ)+1)^9 * Real.exp (-(t*n)))

def allowance (t : ℝ) (n : ℕ) := estimate t n + Real.sqrt (estimate t n)

def missed (B g t : ℝ) (n : ℕ) :=
  g⁻¹ * ((4*B) * (((n:ℝ)+1)^4 * allowance t n) + 3 * allowance t n)

def precision (B g t : ℝ) (n : ℕ) :=
  Real.sqrt (6*allowance t n + missed B g t n)

theorem estimate_pos (t : ℝ) (n : ℕ) : 0 ≤ estimate t n := by
  unfold estimate; positivity

theorem allowance_spec (t : ℝ) (n : ℕ) :
    0 ≤ allowance t n ∧ estimate t n ≤ allowance t n ∧ estimate t n ≤ allowance t n ^ 2 := by
  have he := estimate_pos t n
  unfold allowance
  refine ⟨by positivity,le_add_of_nonneg_right (by positivity),?_⟩
  exact (Real.sq_sqrt he).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left he) 2)

theorem precision_spec (hB : 0 ≤ B) (hg : 0 < g) (t : ℝ) (n : ℕ) :
    0 ≤ precision B g t n ∧
    allowance t n + (5 * allowance t n + missed B g t n) ≤ precision B g t n ^ 2 ∧
    4*(B*((n:ℝ)+1)^4)*allowance t n + 3*allowance t n ≤ g*missed B g t n := by
  have hp := (allowance_spec t n).1
  have hm : 0 ≤ missed B g t n := by unfold missed; positivity
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩
  · rw [precision,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  rw [missed,mul_inv_cancel_left₀ hg.ne']
  exact le_of_eq (by ring)

theorem precision_decays (hB : 0 ≤ B) (hg : 0 < g) (ht : 0 < t) :
    Decays (precision B g t) := by
  have he : Decays (estimate t) := ((decays_exp ht).pow 9).scale (by norm_num : (0:ℝ) ≤ 32)
  have ha : Decays (allowance t) := he.add he.sqrt
  have hm : Decays (missed B g t) :=
    (((ha.pow 4).scale (show 0 ≤ 4*B by positivity)).add
      (ha.scale (by norm_num : (0:ℝ) ≤ 3))).scale (inv_nonneg.mpr hg.le)
  exact ((ha.scale (by norm_num : (0:ℝ) ≤ 6)).add hm).sqrt

end Ribbon
end Kitaev
