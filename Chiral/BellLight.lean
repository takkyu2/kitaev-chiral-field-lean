module

public import Chiral.BellMap

/-!
# Propagation bounds for either orientation of the frequency filter
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Thermal
open Frequency MeasureTheory Real
open scoped MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d] {H X Y A B P : Op d} {F : Frame d}
variable {a b s t u v g M r : ℝ}

theorem shifted_light (hh : H.IsHermitian) (hf : Diagonalizes H F) (hb : 0 < b)
    (G : Op d →L[ℂ] Op d) (hs : 0 ≤ s)
    (h : ∀ t, ‖G (evolve H t A)‖ ≤ s * exp (v*|t|-r)) (y : ℝ) :
    ‖G (shifted H F b y A)‖ ≤ 2*s * exp (2*b*v^2-r) := by
  have ha := dual_pos hb
  have he := shifted_time hh hf ha A y
  rw [dual_dual hb] at he
  apply (mul_le_mul_iff_right₀ (mass_pos ha)).mp
  rw [← Real.norm_of_nonneg (mass_pos ha).le,← norm_smul,← G.map_smul_of_tower,
    he,← G.integral_comp_comm (integrable_ripple hh ha A y)]
  have hx := integral_light (f := fun t => G (ripple (dual b) y t • evolve H t A))
    (v := v) (r := r) ha hs (by
      intro x
      rw [map_smul,norm_smul,ripple_norm]
      exact mul_le_mul_of_nonneg_left (h x) (bell_pos _ _).le)
  rw [dual_dual hb] at hx
  simpa only [Real.norm_of_nonneg (mass_pos ha).le] using hx

theorem smear_light (hh : H.IsHermitian) (hf : Diagonalizes H F) (hb : 0 < b)
    (G : Op d →L[ℂ] Op d) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (h : ∀ t, ‖G (evolve H t A)‖ ≤ s * exp (v*|t|-r)) :
    ‖G (act H F (smear b M) A)‖ ≤ (1+b) * (2*s * exp (2*b*v^2-r) * M) := by
  have hi := (shifted_cont H F b A).intervalIntegrable (μ := volume) 0 M
  rw [smear_integral hh hf,← intervalIntegral.integral_of_le hM,
    G.map_smul_of_tower,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos hb).le),
    ← G.intervalIntegral_comp_comm hi]
  apply mul_le_mul (mass_inverse hb) _ (norm_nonneg _) (by positivity)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := M) (f := fun y => G (shifted H F b y A))
    (fun y _ => shifted_light hh hf hb G hs h y)
  simpa only [sub_zero,abs_of_nonneg hM] using he

end Thermal
end Kitaev
