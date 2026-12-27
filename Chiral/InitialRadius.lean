module

public import Chiral.WindowSetup

/-!
# Simultaneous choice of lengths and frequencies using one large integer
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

def startDepth (N : ℕ) (e : ℝ) := ⌈(N:ℝ)^7/e⌉₊
def startRadius (N : ℕ) (e : ℝ) := 64*N*startDepth N e
def startThreshold (N : ℕ) (e : ℝ) := e/(N:ℝ)^6

theorem depth_bounds (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) :
    N ≤ startDepth N e ∧ (N:ℝ)^7/e ≤ startDepth N e ∧
    (startDepth N e:ℝ) ≤ 2*((N:ℝ)^7/e) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hb : (N:ℝ) ≤ (N:ℝ)^7/e := by
    rw [le_div_iff₀ he]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg N) hu).trans
      (le_self_pow₀ hn' (by decide))
  have hw := Nat.le_ceil ((N:ℝ)^7/e)
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (hb.trans hw),hw,?_⟩
  have hv := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^7/e)
  unfold startDepth
  linarith

theorem start_reach (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) :
    8*((N:ℝ)^8/e) ≤ startRadius N e ∧
    (startRadius N e:ℝ)+1 ≤ 256*((N:ℝ)^8/e) := by
  have hh := depth_bounds hn he hu
  have hm : 1 ≤ (N:ℝ)^8/e :=
    (one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ N)).trans ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) hu))
  rw [startRadius]
  push_cast
  simp only [div_eq_mul_inv] at hh hm ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh.2.1 (Nat.cast_nonneg (α := ℝ) N),hm]
  linarith only [mul_le_mul_of_nonneg_left hh.2.2 (Nat.cast_nonneg (α := ℝ) N),hm]

theorem start_area (hn : 1 ≤ N) (he : 0 < e) (hu : e ≤ 1) :
    area (startRadius N e) ≤ 10^6*((N:ℝ)^8/e)^2 := by
  have hh := pow_le_pow_left₀ (by positivity) (start_reach hn he hu).2 2
  unfold area
  linarith only [hh,sq_nonneg ((N:ℝ)^8/e)]

end Shell
end Kitaev
