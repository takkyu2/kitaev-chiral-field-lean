module

public import Chiral.Model

/-!
# Dyadic polynomials for the hard edge of a positive contraction
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace LocalMoment
open Polynomial Filter Real Set MeasureTheory
open scoped Topology

/-- Normalized Fejér polynomial in the squared spectral variable. -/
def fejer : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => fejer k * (1 - C ((2:ℝ)^k)^2 * X * fejer k)

def peak (k : ℕ) : ℝ[X] := (fejer k)^2

theorem fejer_degree (k : ℕ) : (fejer k).natDegree + 1 ≤ 2^k := by
  induction k with
  | zero => simp [fejer]
  | succ k ih =>
    rw [fejer,pow_succ (2:ℕ) k]
    have h := natDegree_mul_le (p := C ((2:ℝ)^k)^2 * X) (q := fejer k)
    have hc := natDegree_mul_le (p := C ((2:ℝ)^k)^2) (q := X)
    rw [natDegree_pow,natDegree_C,natDegree_X] at hc
    have hs := natDegree_sub_le (1 : ℝ[X]) (C ((2:ℝ)^k)^2 * X * fejer k)
    rw [natDegree_one] at hs
    have ht := natDegree_mul_le (p := fejer k)
      (q := 1 - C ((2:ℝ)^k)^2 * X * fejer k)
    omega

theorem peak_degree (k : ℕ) : (peak k).natDegree < 2^(k+1) := by
  have h := fejer_degree k
  rw [peak,natDegree_pow,pow_succ]
  omega

theorem fejer_step (k : ℕ) (x : ℝ) :
    eval x (fejer (k+1)) =
      eval x (fejer k) * (1 - ((2:ℝ)^k)^2 * x * eval x (fejer k)) := by
  simp [fejer]

theorem fejer_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    0 ≤ eval x (fejer k) ∧ eval x (fejer k) ≤ 1 ∧
      ((2:ℝ)^k)^2 * x * eval x (fejer k) ≤ 1 := by
  induction k with
  | zero => simpa [fejer] using h1
  | succ k ih =>
    have hn := ih.1
    have hp := sub_nonneg.mpr ih.2.2
    rw [fejer_step,pow_succ (2:ℝ) k]
    refine ⟨mul_nonneg hn hp, ?_,?_⟩
    · exact (mul_le_of_le_one_right hn (sub_le_self _ (by positivity))).trans ih.2.1
    have he (a b : ℝ) : (a*2)^2*x*(b*(1-a^2*x*b)) =
        1 - (1-2*a^2*x*b)^2 := by ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)

theorem fejer_neg (s : ℝ) (k : ℕ) : 1 ≤ eval (-(s^2)) (fejer k) := by
  induction k with
  | zero => simp [fejer]
  | succ k ih =>
    rw [fejer_step]
    apply one_le_mul_of_one_le_of_one_le ih
    rw [mul_neg,neg_mul,sub_neg_eq_add]
    exact le_add_of_nonneg_right (by have := zero_le_one.trans ih; positivity)

theorem peak_growth (s : ℝ) (k : ℕ) :
    1 + ((2:ℝ)^k * s)^2 ≤ eval (-(s^2)) (peak (k+1)) := by
  have ih := fejer_neg s k
  have hh := fejer_neg s (k+1)
  rw [peak,eval_pow]
  refine le_trans ?_ (le_self_pow₀ hh (by decide : 2 ≠ 0))
  rw [fejer_step,mul_neg,neg_mul,sub_neg_eq_add,mul_pow]
  refine le_trans ?_ (le_mul_of_one_le_left (by have := zero_le_one.trans ih; positivity) ih)
  exact add_le_add_right (le_mul_of_one_le_right (by positivity) ih) _

theorem peak_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    0 ≤ eval x (peak k) ∧ eval x (peak k) ≤ 1 ∧
      (((2:ℝ)^k)^2 * x)^2 * eval x (peak k) ≤ 1 := by
  obtain ⟨ha,hb,hc⟩ := fejer_bounds h0 h1 k
  rw [peak,eval_pow,← mul_pow]
  exact ⟨sq_nonneg _,pow_le_one₀ ha hb, pow_le_one₀ (by positivity) hc⟩

/-- A polynomial upper bound on the resolvent mode with one positive error polynomial. -/
theorem interpolant {D : ℝ[X]} {d : ℕ} {m s : ℝ} (hdeg : D.natDegree < d)
    (hn : ∀ x, 0 ≤ x → 0 ≤ eval x D)
    (hs : 0 < s) (hg : 1+(m*s)^2 ≤ eval (-(s^2)) D) :
    ∃ P : ℝ[X], P.natDegree < d ∧ ∀ x : ℝ, 0 ≤ x →
      x / (s^2+x) ≤ eval x P ∧ eval x P ≤
        x / (s^2+x) + eval x D / (1 + (m * s)^2) := by
  let b := eval (-(s^2)) D
  have hb : 1 + (m * s)^2 ≤ b := hg
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (a := -(s^2)) (p := D)
  have hdegQ : Q.natDegree < d := by
    by_cases h : Q = 0
    · rw [h,natDegree_zero]; omega
    have hh := natDegree_sub_le D (C b)
    dsimp [b] at hh
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C,natDegree_C] at hh
    omega
  refine ⟨1 + C (s^2/b)*Q,?_,?_⟩
  · have ha := natDegree_mul_le (p := C (s^2/b)) (q := Q)
    rw [natDegree_C] at ha
    have hc := natDegree_add_le (1 : ℝ[X]) (C (s^2/b)*Q)
    rw [natDegree_one] at hc
    omega
  intro x hx
  rw [eval_add,eval_one,eval_mul,eval_C]
  have hd := congrArg (eval x) hQ
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C,sub_neg_eq_add,add_comm x] at hd
  change eval x D - b = (s^2+x)*eval x Q at hd
  have ht : 0 < s^2+x := by positivity
  have hD : 0 ≤ eval x D := hn x hx
  have he : 1+s^2/b*eval x Q - x/(s^2+x) = s^2/(s^2+x)*(eval x D/b) := by
    field_simp
    linear_combination -(s^2) * hd
  have he' : 0 ≤ s^2/(s^2+x)*(eval x D/b) := by positivity
  have ha : s^2/(s^2+x)*(eval x D/b) ≤ eval x D / (1 + (m*s)^2) := by
    refine le_trans (mul_le_of_le_one_left (by positivity) ((div_le_one ht).mpr
      (le_add_of_nonneg_right hx))) ?_
    exact div_le_div_of_nonneg_left hD (by positivity) hb
  constructor <;> linarith only [he,he',ha]

end LocalMoment
end Kitaev
