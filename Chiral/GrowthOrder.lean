module

public import Chiral.RoundStep

/-!
# Bookkeeping for powers of a common large integer
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Schedule
open Iteration Scale Shell Soft
open scoped MatrixOrder

variable {N i j n m k : ℕ} {a b c x y : ℝ} {u v w : ℤ}

def power (N : ℕ) (u : ℤ) : ℝ := (N:ℝ)^u

structure Base (N : ℕ) : Prop where
  large : 10^40 ≤ (N:ℝ)

namespace Base
variable (h : Base N)
include h

theorem two : (2:ℝ) ≤ N := by linarith only [h.large]
theorem one : (1:ℝ) ≤ N := one_le_two.trans h.two
theorem pos : (0:ℝ) < N := zero_lt_one.trans_le h.one
theorem nat : 1 ≤ N := by exact_mod_cast h.one
theorem positive (u : ℤ) : 0 < power N u := zpow_pos h.pos _
theorem mono (h₀ : u ≤ v) : power N u ≤ power N v := zpow_le_zpow_right₀ h.one h₀
theorem unit (h₀ : 0 ≤ u) : 1 ≤ power N u := by simpa [power] using h.mono h₀
theorem tiny (h₀ : u ≤ 0) : power N u ≤ 1 := by simpa [power] using h.mono h₀
theorem add (u v : ℤ) : power N (u+v) = power N u * power N v := zpow_add₀ h.pos.ne' _ _
theorem sub (u v : ℤ) : power N (u-v) = power N u / power N v := zpow_sub₀ h.pos.ne' _ _
omit h in
theorem times (u : ℤ) (n : ℕ) : power N (u*n) = power N u ^ n := by
  rw [power,_root_.zpow_mul,zpow_natCast,power]
end Base

theorem nat_power (N n : ℕ) : (↑(N^n):ℝ) = power N n := by rw [power,zpow_natCast,Nat.cast_pow]

structure Cost (N : ℕ) (a : ℝ) (u : ℤ) : Prop where
  base : Base N
  nn : 0 ≤ a
  le : a ≤ power N u

theorem Base.exact (h : Base N) (u : ℤ) : Cost N (power N u) u :=
  ⟨h,(h.positive _).le,le_rfl⟩

theorem Base.exponent (h : Base N) (n : ℕ) : Cost N (↑(N^n)) n := by
  rw [nat_power]; exact h.exact _

theorem Base.self (h : Base N) : Cost N N 1 :=
  ⟨h,h.pos.le,by simp [power]⟩

theorem Base.fixed (h : Base N) (hc : 0 ≤ a) (ha : a ≤ 10^40) : Cost N a 1 :=
  ⟨h,hc,(ha.trans h.large).trans h.self.le⟩

namespace Cost

theorem up (h : Cost N a u) (hh : u ≤ v) : Cost N a v :=
  ⟨h.base,h.nn,h.le.trans (h.base.mono hh)⟩

theorem weaken (h : Cost N a u) (hh : u ≤ v) : a ≤ power N v := (h.up hh).le
theorem unit (h : Cost N a u) (hh : u ≤ 0) : a ≤ 1 := h.le.trans (h.base.tiny hh)

theorem mul (h : Cost N a u) (k : Cost N b v) : Cost N (a*b) (u+v) :=
  ⟨h.base,mul_nonneg h.nn k.nn,by rw [h.base.add]; exact mul_le_mul h.le k.le k.nn (h.base.positive _).le⟩

theorem div (h : Cost N a u) (v : ℤ) : Cost N (a/power N v) (u-v) :=
  ⟨h.base,div_nonneg h.nn (h.base.positive _).le,by
    rw [h.base.sub]; exact div_le_div_of_nonneg_right h.le (h.base.positive _).le⟩

theorem pow (h : Cost N a u) (n : ℕ) : Cost N (a^n) (u*n) :=
  ⟨h.base,pow_nonneg h.nn _,by rw [Base.times]; exact pow_le_pow_left₀ h.nn h.le _⟩

theorem add (h : Cost N a u) (k : Cost N b v) : Cost N (a+b) (max u v+1) := by
  refine ⟨h.base,add_nonneg h.nn k.nn,?_⟩
  rw [h.base.add,show power N 1 = (N:ℝ) by simp [power]]
  have hl := h.weaken (le_max_left u v)
  have hr := k.weaken (le_max_right u v)
  linarith only [hl,hr,mul_le_mul_of_nonneg_left h.base.two (h.base.positive (max u v)).le]

end Cost

end Schedule
end Kitaev
