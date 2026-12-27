module

public import Chiral.Model

/-!
# Short Euler products on vectors with a uniform factorial radius
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace AnalyticCore
open Filter
open scoped MatrixOrder

open Topology
variable {A E : Type} [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {j : A →ₗ[ℂ] E} {T : Module.End ℂ A} {x y : A} {f g : E}
variable {z : ℂ} {t s C a b : ℝ} {n k m : ℕ}

def SeriesBound (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) (C : ℝ) :=
  ∀ x, ∃ a : ℝ, 0 ≤ a ∧ ∀ n : ℕ, ‖j ((T^n) x)‖ ≤ C^n * n.factorial * a

theorem SeriesBound.rotate (h : SeriesBound j T C) (hz : ‖z‖ = 1) :
    SeriesBound j (z • T) C := by
  intro x
  obtain ⟨a,ha,hx⟩ := h x
  refine ⟨a,ha,fun n => ?_⟩
  rw [smul_pow,LinearMap.smul_apply,map_smul,norm_smul,norm_pow,hz,one_pow,one_mul]
  exact hx n

def step (T : Module.End ℂ A) (s : ℝ) := (s:ℂ) • T + 1

theorem step_apply (T : Module.End ℂ A) (s : ℝ) (x : A) :
    step T s x = (s:ℂ) • T x + x := rfl

theorem step_iter (T : Module.End ℂ A) (s : ℝ) (n : ℕ) (x : A) :
    T ((step T s ^ n) x) = (step T s ^ n) (T x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp,step_apply,map_add,map_smul,ih]

theorem step_sum (j : A →ₗ[ℂ] E) (T : Module.End ℂ A) (s : ℝ) (n : ℕ) (x : A) :
    j ((step T s ^ n) x) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ) • ((s:ℂ)^k • j ((T^k) x)) := by
  rw [step,(Commute.one_right _).add_pow,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [one_pow,mul_one,← Nat.cast_comm,← nsmul_eq_mul,smul_pow,LinearMap.smul_apply,LinearMap.smul_apply,
    map_nsmul,map_smul,Nat.cast_smul_eq_nsmul]

theorem half_sum (n : ℕ) : (∑ k ∈ Finset.range n, ((1:ℝ)/2)^k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num : (1:ℝ)/2-1 < 0)]
  linarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]

theorem step_bound (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hx : ∀ k : ℕ, ‖j ((T^k) x)‖ ≤ C^k * k.factorial * a)
    (hs : 0 ≤ s) (hn : (n:ℝ)*s*C ≤ 1/2) :
    ‖j ((step T s ^ n) x)‖ ≤ 2*a := by
  rw [step_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (half_sum (n+1)) ha)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_smul,norm_smul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx k) (by positivity))
    (by positivity)).trans
  have hd : (k.factorial:ℝ)*n.choose k ≤ (n:ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm.le.trans
      (Nat.descFactorial_le_pow n k)
  calc
    _ = ((k.factorial:ℝ)*n.choose k) * (s^k*C^k*a) := by ring
    _ ≤ (n:ℝ)^k * (s^k*C^k*a) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = ((n:ℝ)*s*C)^k*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn k) ha

end AnalyticCore
end Kitaev
