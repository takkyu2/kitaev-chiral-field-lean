module

public import Chiral.ShortWave

/-!
# Integration of the low-time Taylor polynomial of a general Schwartz profile
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Real
open scoped MatrixOrder

open MeasureTheory FourierTransform Real Frequency
open scoped SchwartzMap FourierTransform

variable {m k : ℕ} {x g : ℝ}

def polyAt (a : ℕ → ℂ) (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, a j * (x:ℂ)^j

def modes (w : 𝓢(ℝ,ℂ)) (g : ℝ) (m j : ℕ) (s : ℝ) :=
  if 30*|timeScale g*s| ≤ m then
    w s * ((((timeScale g*s:ℝ):ℂ)*Complex.I)^j / j.factorial) else 0

def series (w : 𝓢(ℝ,ℂ)) (g : ℝ) (m : ℕ) (j : ℕ) := ∫ s, modes w g m j s

theorem modes_int (w : 𝓢(ℝ,ℂ)) (g : ℝ) (m j : ℕ) : Integrable (modes w g m j) := by
  let f := fun s : ℝ => w s * ((((timeScale g*s:ℝ):ℂ)*Complex.I)^j / j.factorial)
  have hi : Integrable f := by
    apply ((w.integrable_pow_mul volume j).mul_const (‖timeScale g‖^j/j.factorial)).mono'
    · have hc : Continuous f := by unfold f; fun_prop
      exact hc.aestronglyMeasurable
    filter_upwards with s
    simp only [f,norm_mul,Complex.norm_real,Complex.norm_I,norm_div,norm_pow,
      Complex.norm_natCast,mul_pow]
    exact le_of_eq (by ring)
  exact hi.indicator (measurableSet_le (by fun_prop) measurable_const :
    MeasurableSet {s : ℝ | 30*|timeScale g*s| ≤ m})

theorem sum_modes (w : 𝓢(ℝ,ℂ)) (g : ℝ) (m : ℕ) (s x : ℝ) :
    (∑ j ∈ Finset.range m, modes w g m j s * (x:ℂ)^j) =
      w s * (if 30*|timeScale g*s| ≤ m then phasePoly m (timeScale g*s) x else 0) := by
  by_cases h : 30*|timeScale g*s| ≤ m
  · simp only [modes,h,ite_true,phasePoly,mul_assoc,Finset.mul_sum]
  simp only [modes,ite_eq_right h,zero_mul,mul_zero,Finset.sum_const_zero]

theorem integrated (w : 𝓢(ℝ,ℂ)) (g : ℝ) (m : ℕ) (x : ℝ) :
    let f := fun s => w s * (if 30*|timeScale g*s| ≤ m then phasePoly m (timeScale g*s) x else 0)
    Integrable f ∧ (∫ s, f s) = polyAt (series w g m) m x := by
  dsimp only
  simp_rw [← sum_modes]
  have hi : ∀ j ∈ Finset.range m, Integrable (fun s => modes w g m j s * (x:ℂ)^j) :=
    fun j _ => (modes_int w g m j).mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_mul_const,polyAt,series]

theorem inversion (v : 𝓢(ℝ,ℂ)) (g x : ℝ) :
    (∫ s : ℝ, (𝓕 v) s * osc x (timeScale g * s)) = v (x/g) := by
  have he : (𝓕⁻ (𝓕 v)) (x/g) = v (x/g) := by rw [fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with s
  rw [Real.inner_apply]
  change _ = (Real.fourierChar (s*(x/g)) : ℂ) * (𝓕 v) s
  rw [Real.fourierChar_apply,osc,timeScale,mul_comm,
    show 2*π/g*s*x = 2*π*(s*(x/g)) by ring]

end Shell
end Kitaev
