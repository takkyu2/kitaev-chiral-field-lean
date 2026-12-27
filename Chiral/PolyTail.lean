module

public import Chiral.FourierTrunc

/-!
# Uniform polynomial accuracy from finite moments of a Fourier transform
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
open scoped ContDiff SchwartzMap FourierTransform

variable {m k : ℕ} {x g ε b : ℝ} {f q : ℝ → ℝ}

def Approx (m : ℕ) (f : ℝ → ℝ) (ε : ℝ) :=
  ∃ a : ℕ → ℂ, ∀ x : ℝ, |x| ≤ 10 → ‖(f x:ℂ) - polyAt a m x‖ ≤ ε

def RapidPoly (k : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ g : ℝ, 0 < g → ∀ m : ℕ, 0 < m → k ≤ m →
    Approx m (F g) (b/(g*m)^k)

theorem Approx.mono (h : Approx m f ε) (he : ε ≤ b) : Approx m f b := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun x hx => (ha x hx).trans he⟩

theorem Approx.add (h : Approx m f ε) (h' : Approx m q b) :
    Approx m (fun x => f x + q x) (ε+b) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := h'
  refine ⟨fun j => a j + c j,fun x hx => ?_⟩
  simp only [polyAt,add_mul,Finset.sum_add_distrib,Complex.ofReal_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (ha _ hx) (hc _ hx))

theorem Approx.zero (he : 0 ≤ ε) (h : ∀ x, |x| ≤ 10 → f x = 0) : Approx m f ε :=
  ⟨fun _ => 0,fun x hx => by simpa [h x hx,polyAt] using he⟩

theorem phase_all (hm : 0 < m) (hk : k ≤ m) (hx : |x| ≤ 10) (s : ℝ) :
    ‖osc x s - (if 30*|s| ≤ m then phasePoly m s x else 0)‖ ≤ 2*(30*|s|/m)^k := by
  split
  next h => exact phase_short hm hk hx h
  next h =>
    rw [sub_zero,osc_norm]
    have he := one_le_pow₀ ((one_le_div (by positivity : (0:ℝ)< m)).mpr (le_of_not_ge h))
      (n := k)
    linarith

def expense (w : 𝓢(ℝ,ℂ)) (k : ℕ) :=
  (∫ s : ℝ, ‖s‖^k * ‖w s‖) * (2*(60*π)^k)

theorem expense_nn (w : 𝓢(ℝ,ℂ)) (k : ℕ) : 0 ≤ expense w k :=
  mul_nonneg (integral_nonneg fun s => by positivity) (by positivity)

theorem series_error (v : 𝓢(ℝ,ℂ)) (hg : 0 < g) (hm : 0 < m) (hk : k ≤ m) (hx : |x| ≤ 10) :
    ‖v (x/g) - polyAt (series (𝓕 v) g m) m x‖ ≤ expense (𝓕 v) k / (g*m)^k := by
  let w : 𝓢(ℝ,ℂ) := 𝓕 v
  have hi : Integrable (fun s : ℝ => w s * osc x (timeScale g * s)) := by
    apply (w.integrable (μ := volume)).norm.mono'
    · exact (w.continuous.mul (by unfold osc; fun_prop)).aestronglyMeasurable
    filter_upwards with s
    rw [norm_mul,osc_norm,mul_one]
  obtain ⟨hp,he⟩ := integrated w g m x
  rw [← inversion,← he,← integral_sub hi hp]
  let c := 2*(60*π)^k / (g*m)^k
  apply (norm_integral_le_of_norm_le ((w.integrable_pow_mul volume k).mul_const c)
    (Filter.Eventually.of_forall (fun s => ?_))).trans_eq
  · rw [integral_mul_const,expense,mul_div_assoc]
  change ‖w s * _ - w s * _‖ ≤ _
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (phase_all hm hk hx (timeScale g*s)) (norm_nonneg _)).trans_eq
  have ht : 0 ≤ 2*π/g := by positivity
  rw [timeScale,abs_mul,abs_of_nonneg ht,Real.norm_eq_abs]
  unfold c
  rw [show 30*(2*π/g*|s|)/m = (60*π)*|s|/(g*m) by ring,div_pow,mul_pow]
  ring

theorem rapid_of_schwartz (v : 𝓢(ℝ,ℂ)) (he : ∀ g, 0 < g → ∀ x, v (x/g) = (f (x/g):ℂ))
    (k : ℕ) : RapidPoly k (fun g x => f (x/g)) := by
  refine ⟨_,expense_nn (𝓕 v) k,fun g hg m hm hk => ⟨series (𝓕 v) g m,fun x hx => ?_⟩⟩
  rw [← he g hg]
  exact series_error v hg hm hk hx

theorem rapid_of_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) : RapidPoly k (fun g x => f (x/g)) := by
  let v : 𝓢(ℝ,ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  exact rapid_of_schwartz v (fun _ _ _ => rfl) _

end Shell
end Kitaev
