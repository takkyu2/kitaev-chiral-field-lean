module

public import Chiral.Primitive

/-!
# Two norm integrals independent of the Hilbert-space dimension
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Frequency
open MeasureTheory FourierTransform Real
open scoped SchwartzMap FourierTransform

variable {d : Type} [Fintype d] [DecidableEq d] {A X Y : Op d} {s t g : ℝ}

def sandwichMap (X Y : Op d) : Op d →L[ℂ] Op d :=
  LinearMap.toContinuousLinearMap ((LinearMap.mulRight ℂ Y).comp (LinearMap.mulLeft ℂ X))

theorem sandwich_integral (X Y : Op d) {f : ℝ → Op d} {μ : Measure ℝ} (hf : Integrable f μ) :
    X * (∫ z, f z ∂μ) * Y = ∫ z, X * f z * Y ∂μ :=
  ((sandwichMap X Y).integral_comp_comm hf).symm

theorem sandwich_interval (X Y : Op d) {f : ℝ → Op d} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    X * (∫ z in a..b, f z) * Y = ∫ z in a..b, X * f z * Y :=
  ((sandwichMap X Y).intervalIntegral_comp_comm hf).symm

def timeAnti (A V : Op d) (u : ℝ) := Complex.I • ∫ z in (0:ℝ)..u, evolve A z V

theorem timeAnti_cont (A V : Op d) : Continuous (timeAnti A V) :=
  (continuous_const (y := Complex.I)).smul
    (intervalIntegral.continuous_primitive (μ := volume) (evolve_cont A V).intervalIntegrable 0)

theorem timeAnti_le (ha : A.IsHermitian) (V : Op d) (u : ℝ) :
    ‖timeAnti A V u‖ ≤ ‖V‖ * |u| := by
  rw [timeAnti,norm_smul,Complex.norm_I,one_mul]
  simpa only [sub_zero] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := u) (f := fun z => evolve A z V) (fun z _ => (evolve_norm ha z V).le))

theorem timeAnti_block (hx : X * A = s • X) (hy : A * Y = t • Y) (V : Op d) (u : ℝ) :
    X * timeAnti A V u * Y = primitive (s-t) u • (X * V * Y) := by
  rw [timeAnti,Matrix.mul_smul,Matrix.smul_mul,
    sandwich_interval _ _ ((evolve_cont A V).intervalIntegrable 0 u)]
  simp only [evolve_block hx hy,intervalIntegral.integral_smul_const,smul_smul,primitive]

def windowed (g : ℝ) (F : ℝ → Op d) (u : ℝ) := wave u • F (timeScale g * u)

theorem window_le (hg : 0 < g) {F : ℝ → Op d} {C : ℝ} {n : ℕ}
    (hf : ∀ u, ‖F u‖ ≤ C * |u|^n) (u : ℝ) :
    ‖windowed g F u‖ ≤ ‖u‖^n * ‖wave u‖ * (C * timeScale g ^ n) := by
  rw [windowed,norm_smul]
  apply (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans_eq
  rw [abs_mul,mul_pow,abs_of_pos (time_pos hg),Real.norm_eq_abs]
  ring

theorem window_int (hg : 0 < g) {F : ℝ → Op d} {C : ℝ} {n : ℕ}
    (hc : Continuous F) (hf : ∀ u, ‖F u‖ ≤ C * |u|^n) : Integrable (windowed g F) := by
  have he : Continuous (windowed g F) :=
    wave.continuous.smul (hc.comp (continuous_const.mul continuous_id))
  exact ((wave.integrable_pow_mul volume n).mul_const _).mono' he.aestronglyMeasurable
    (Filter.Eventually.of_forall (window_le hg hf))

theorem window_norm (hg : 0 < g) {F : ℝ → Op d} {C : ℝ} {n : ℕ}
    (hf : ∀ u, ‖F u‖ ≤ C * |u|^n) :
    ‖∫ u, windowed g F u‖ ≤ moment n * (C * timeScale g ^ n) := by
  apply (norm_integral_le_of_norm_le ((wave.integrable_pow_mul volume n).mul_const _)
    (Filter.Eventually.of_forall (window_le hg hf))).trans_eq
  rw [integral_mul_const,moment]

theorem window_block (hg : 0 < g) {F : ℝ → Op d} {C : ℝ} {n : ℕ}
    (hc : Continuous F) (hf : ∀ u, ‖F u‖ ≤ C * |u|^n)
    (X Y V : Op d) {k : ℝ → ℂ} (hb : ∀ u, X * F u * Y = k u • V) :
    X * (∫ u, windowed g F u) * Y =
      (∫ u : ℝ, wave u * k (timeScale g * u)) • V := by
  rw [sandwich_integral _ _ (window_int hg hc hf)]
  simp only [windowed,Matrix.mul_smul,Matrix.smul_mul,hb,smul_smul,integral_smul_const]

end Frequency
end Kitaev
