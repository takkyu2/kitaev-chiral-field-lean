module

public import Chiral.EchoIntegral
public import Chiral.TimeFormula

/-!
# Real even window and reflection of the time primitive
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace PlaneSpin
open Filter Majorana Paths FluxBound Swap Shell Bloch Matter Frequency
open scoped MatrixOrder

open Topology
variable {x y u v C D : ℝ} {z w : ℂ} {m n : ℕ}
variable {A B X Y : Family} {F G : Probe x y}


open MeasureTheory FourierTransform Real

theorem wave_real (r : ℝ) : star (wave r) = wave (-r) := by
  have h (s : ℝ) : wave s = ∫ x : ℝ, Real.fourierChar (-(x*s)) • profile x := by
    rw [wave,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  rw [h,h,Complex.star_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  change conj ((Real.fourierChar (-(t*r)):ℂ) * profile t) =
    (Real.fourierChar (-(t * -r)):ℂ) * profile t
  rw [profile_apply,map_mul,Complex.conj_ofReal,Real.fourierChar_apply,Real.fourierChar_apply,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

variable {d : Type} [Fintype d] [DecidableEq d]

theorem anti_reverse (H X : Op d) (u : ℝ) :
    timeAnti H X (-u) = star Complex.I • (∫ r in (0:ℝ)..u, evolve H (-r) X) := by
  rw [timeAnti,intervalIntegral.integral_comp_neg (fun z => evolve H z X),neg_zero,
    intervalIntegral.integral_symm (-u),show star Complex.I = -Complex.I from Complex.conj_I,
    neg_smul,smul_neg]

theorem window_reverse (g : ℝ) (P : ℝ → Op d) :
    (∫ r, windowed g P r) = ∫ r : ℝ, star (wave r) • P (-(timeScale g*r)) := by
  rw [← integral_neg_eq_self (windowed g P) volume]
  simp only [windowed,mul_neg,wave_real]

end PlaneSpin
end Kitaev
