module

public import Chiral.Fejer
public import Chiral.FluxCost

/-!
# Comparison of square-root expectations by matching finitely many moments
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace LocalMoment
open Polynomial Filter Real Set MeasureTheory
open scoped Topology


def resolventMode (x s : ℝ) := x / (s^2+x)

theorem resolvent_integral {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (resolventMode x) (Ioi 0) ∧
    (∫ s in Ioi 0, resolventMode x s) = π/2 * √x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    unfold resolventMode
    simp
  have hr := sqrt_pos.mpr h
  let f := fun s => arctan (s/√x) * √x
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    unfold f
    fun_prop
  have hd (s : ℝ) (_hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt f (resolventMode x s) s := by
    have h' := ((hasDerivAt_arctan _).comp s
      ((hasDerivAt_id' s).div_const (√x))).mul_const (√x)
    convert h' using 1
    · rfl
    unfold resolventMode
    field_simp
    rw [Real.sq_sqrt h.le]
    ring
  have hg (s : ℝ) (_hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ resolventMode x s := by
    unfold resolventMode; positivity
  have ht : Tendsto f atTop (𝓝 (π/2*√x)) := (FluxBound.atan_limit hr).mul_const _
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hg ht,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hg ht]; simp [f]⟩

theorem cutoff_integral {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => 1 / (1+(m*s)^2)) (Ioi 0) ∧
      (∫ s in Ioi 0, 1 / (1+(m*s)^2)) = π/2 / m := by
  have h (s : ℝ) : 1 / (1+(m*s)^2) = resolventMode ((m⁻¹)^2) s := by
    unfold resolventMode
    field_simp
    ring
  simp_rw [h]
  simpa only [Real.sqrt_sq (inv_pos.mpr hm).le,div_eq_mul_inv] using
    resolvent_integral (sq_nonneg m⁻¹)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x a : ι → ℝ} {y b : κ → ℝ} {d k : ℕ}

def Matches (x a : ι → ℝ) (y b : κ → ℝ) (d : ℕ) : Prop :=
  ∀ j : ℕ, j < d → ∑ i, a i * (x i)^j = ∑ i, b i * (y i)^j

theorem Matches.symm (hm : Matches x a y b d) : Matches y b x a d :=
  fun i hi => (hm i hi).symm

theorem Matches.poly (hm : Matches x a y b d) {P : ℝ[X]} (hp : P.natDegree < d) :
    ∑ i, a i * eval (x i) P = ∑ i, b i * eval (y i) P := by
  simp_rw [eval_eq_sum_range' hp,Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Finset.mul_sum,mul_left_comm (P.coeff j)] using
    congrArg (P.coeff j * ·) (hm j (Finset.mem_range.mp hj))

def greenSum (x a : ι → ℝ) (s : ℝ) := ∑ i, a i * resolventMode (x i) s

def absSum (x a : ι → ℝ) := ∑ i, a i * √(x i)

theorem green_integral (hx : ∀ i, 0 ≤ x i) (a : ι → ℝ) :
    IntegrableOn (greenSum x a) (Ioi 0) ∧
    (∫ s in Ioi 0, greenSum x a s) = π/2 * absSum x a := by
  have h (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn
      (fun s => a i * resolventMode (x i) s) (Ioi 0) :=
    (resolvent_integral (hx i)).1.const_mul _
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [show (fun s => greenSum x a s) = (fun s => ∑ i, a i * resolventMode (x i) s) from rfl,
    integral_finsetSum _ h,absSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,(resolvent_integral (hx i)).2,mul_left_comm]

def weighted (y b : κ → ℝ) (D : ℝ[X]) := ∑ i, b i * eval (y i) D

theorem green_comparison {D : ℝ[X]} {m : ℝ} (hdeg : D.natDegree < d)
    (hn : ∀ x, 0 ≤ x → 0 ≤ eval x D)
    (hg : ∀ s : ℝ, 1+(m*s)^2 ≤ eval (-(s^2)) D)
    (hm : Matches x a y b d)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {s : ℝ} (hs : 0 < s) :
    greenSum x a s ≤ greenSum y b s + weighted y b D * (1 / (1 + (m*s)^2)) := by
  obtain ⟨P,hp,he⟩ := interpolant hdeg hn hs (hg s)
  calc
    _ ≤ ∑ i, a i * eval (x i) P :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he _ (hx i)).1 (ha i)
    _ = ∑ i, b i * eval (y i) P := hm.poly hp
    _ ≤ ∑ i, b i * (resolventMode (y i) s +
        eval (y i) D / (1 + (m*s)^2)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he _ (hy i)).2 (hb i)
    _ = _ := by
      simp only [greenSum,weighted,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem matches_upper {D : ℝ[X]} {m : ℝ} (hdeg : D.natDegree < d)
    (hn : ∀ x, 0 ≤ x → 0 ≤ eval x D)
    (hg : ∀ s : ℝ, 1+(m*s)^2 ≤ eval (-(s^2)) D) (hm' : 0 < m)
    (hm : Matches x a y b d)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    absSum x a ≤ absSum y b + weighted y b D / m := by
  obtain ⟨h₁,h₁'⟩ := green_integral hx a
  obtain ⟨h₂,h₂'⟩ := green_integral hy b
  obtain ⟨h₃,h₃'⟩ := cutoff_integral hm'
  have h := setIntegral_mono_on h₁ (h₂.add (h₃.const_mul (weighted y b D)))
    measurableSet_Ioi (fun _ hs => green_comparison hdeg hn hg hm hx hy ha hb hs)
  change (∫ s in Ioi 0, greenSum x a s) ≤
    ∫ s in Ioi 0, greenSum y b s + weighted y b D * (1 / (1+(m*s)^2)) at h
  rw [h₁',integral_add h₂ (h₃.const_mul _), h₂',integral_const_mul,h₃'] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < π/2)
  exact le_trans h (le_of_eq (by ring))

/-- Two-sided estimate with spectral concentration required on just the reference side. -/
theorem matches_bound {D : ℝ[X]} {m : ℝ} (hdeg : D.natDegree < d)
    (hn : ∀ x, 0 ≤ x → 0 ≤ eval x D)
    (hg : ∀ s : ℝ, 1+(m*s)^2 ≤ eval (-(s^2)) D) (hm' : 0 < m)
    (hm : Matches x a y b d)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    |absSum x a - absSum y b| ≤ weighted y b D / m := by
  have he : weighted x a D = weighted y b D := hm.poly hdeg
  have h := matches_upper hdeg hn hg hm' hm.symm hy hx hb ha
  rw [he] at h
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h,matches_upper hdeg hn hg hm' hm hx hy ha hb]

def peakSum (y b : κ → ℝ) (k : ℕ) := ∑ i, b i * eval (y i) (peak (k+1))

theorem matches_sqrt (hm : Matches x a y b (2^(k+2)))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    |absSum x a - absSum y b| ≤ peakSum y b k / (2:ℝ)^k :=
  matches_bound (peak_degree (k+1)) (fun _ _ => by rw [peak,eval_pow]; positivity)
    (fun s => peak_growth s k) (by positivity) hm hx hy ha hb

end LocalMoment
end Kitaev
