module

public import Chiral.WindowSetup

/-!
# Uniform choice of the large parameter for smooth and energy errors
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {r N M m n d K : ℕ} {t u C e a b g v : ℝ}

def smoothFactor (C : ℝ) (n : ℕ) := 200000*10^6*(120^n + 2*C*2^n)

theorem scalar_smooth (hc : 0 ≤ C) (hn : (1:ℝ) ≤ N)
    (h : 18+2*K ≤ n) (hs : 64*smoothFactor C n ≤ N)
    (ha : a ≤ 10^6*(N:ℝ)^(16+2*K)) (_ha' : 0 ≤ a)
    (hb : (N:ℝ) ≤ b) :
    200000*a*((120/(N:ℝ))^n + ((N:ℝ)+1)*C*(2/b)^n) ≤ 1/64 := by
  have hp : 0 < (N:ℝ) := by linarith
  have hp' := hp.trans_le hb
  have he : (120/(N:ℝ))^n + ((N:ℝ)+1)*C*(2/b)^n ≤
      (120^n+2*C*2^n)*N/(N:ℝ)^n := by
    have hv : ((N:ℝ)+1)*C*(2/b)^n ≤ 2*N*C*(2/(N:ℝ))^n := by
      gcongr
      linarith
    apply (add_le_add (le_mul_of_one_le_left (by positivity : 0 ≤ (120/(N:ℝ))^n) hn) hv).trans_eq
    rw [div_pow,div_pow]
    ring
  calc
    _ ≤ 200000*(10^6*(N:ℝ)^(16+2*K))*((120^n+2*C*2^n)*N/(N:ℝ)^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) he
        (by have := hp.trans_le hb; positivity) (by positivity)
    _ = smoothFactor C n * (N:ℝ)^(16+2*K)*N/(N:ℝ)^n := by unfold smoothFactor; ring
    _ ≤ 1/64 := by
      rw [div_le_iff₀ (by positivity)]
      have hv := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)^(16+2*K)*N)
      have ht := pow_le_pow_right₀ hn h
      rw [show 18+2*K = (16+2*K)+1+1 by omega,pow_succ,pow_succ] at ht
      linarith only [hv,ht]

def energyFactor (n : ℕ) := (1+(2:ℝ)^n*2)*momentFactor n*(10^22)^n

theorem scalar_moment (hn : (1:ℝ) ≤ N) (h : 1 ≤ n) (hs : 64*energyFactor n ≤ N)
    (he : 0 < e) (ha : 0 ≤ a) (hb : e⁻¹*a ≤ 10^22/N) :
    momentError n a e ≤ 1/64 := by
  have hp : 0 < (N:ℝ) := by linarith
  have hm := moment_pos n
  unfold momentError
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n)
    (by positivity : 0 ≤ (1+(2:ℝ)^n*2)*momentFactor n)).trans
  rw [div_pow,← mul_div_assoc,← energyFactor,div_le_iff₀ (by positivity)]
  linarith only [hs,le_self_pow₀ hn (by omega : n ≠ 0)]

end Shell
end Kitaev
