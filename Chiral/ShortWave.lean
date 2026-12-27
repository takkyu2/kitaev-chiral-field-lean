module

public import Chiral.Wave

/-!
# Taylor approximation on a time interval of length proportional to the degree
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Real
open scoped MatrixOrder

open Frequency

def phasePoly (m : ℕ) (s x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, (((s:ℂ)*Complex.I)^j / j.factorial)*(x:ℂ)^j

theorem factorial_exp (m : ℕ) : (m:ℝ)^m / m.factorial ≤ 3^m := by
  apply (Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg m) m).trans
  rw [show (m:ℝ) = (m:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem exp_short {m : ℕ} {z : ℂ} {u : ℝ} (hm : 0 < m) (hz : ‖z‖ ≤ u)
    (hu : 3*u ≤ m) :
    ‖Complex.exp z - ∑ j ∈ Finset.range m, z^j / j.factorial‖ ≤ 2*(3*u/m)^m := by
  have hv := (norm_nonneg z).trans hz
  have he : ‖z‖ / (m.succ:ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m.succ)]
    push_cast
    linarith
  apply (Complex.exp_bound' he).trans
  calc
    _ ≤ (u^m/m.factorial)*2 := by gcongr
    _ = 2*((u/m)^m * ((m:ℝ)^m/m.factorial)) := by rw [div_pow]; field_simp
    _ ≤ 2*((u/m)^m * 3^m) := by gcongr; exact factorial_exp _
    _ = _ := by rw [← mul_pow]; ring_nf

theorem phase_short {x s : ℝ} {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (hx : |x| ≤ 10) (hs : 30*|s| ≤ m) :
    ‖osc x s - phasePoly m s x‖ ≤ 2*(30*|s|/m)^k := by
  have he : phasePoly m s x = ∑ j ∈ Finset.range m,
      (((s*x:ℝ):ℂ)*Complex.I)^j / j.factorial := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_mul,show (s:ℂ)*x*Complex.I = s*Complex.I*x by ring,mul_pow]
    ring
  rw [he,osc]
  have hz : ‖((s*x:ℝ):ℂ)*Complex.I‖ ≤ 10*|s| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_comm]
    gcongr
  apply (exp_short hm hz (by linarith)).trans
  rw [show 3*(10*|s|) = 30*|s| by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    ((div_le_one (by positivity)).mpr hs) hk) (by norm_num)

end Shell
end Kitaev
