module

public import Chiral.OrbitSizes

/-!
# Radius of the spin lift at prescribed accuracy
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch
open scoped MatrixOrder

variable {N D K r m n s l w : ℕ} {c t a b v : ℝ}

def outer (N : ℕ) (t : ℝ) := ⌈(N:ℝ)/t⌉₊
def core (N : ℕ) (t : ℝ) := 16*N*outer N t

theorem outer_le (hn : 1 ≤ N) (ht : 0 < t) (hu : t ≤ 1) :
    N ≤ outer N t ∧ (N:ℝ)/t ≤ outer N t ∧ (outer N t:ℝ) ≤ 2*((N:ℝ)/t) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have he : (N:ℝ) ≤ N/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (by positivity) hu)
  have hw := Nat.le_ceil ((N:ℝ)/t)
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (he.trans hw),hw,?_⟩
  have hv := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)/t)
  unfold outer
  linarith

theorem core_le (hn : 1 ≤ N) (ht : 0 < t) (hu : t ≤ 1) :
    2*(core N t:ℝ) ≤ 64*((N:ℝ)^2/t) := by
  rw [core]
  push_cast
  have hv := (outer_le hn ht hu).2.2
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)]

theorem core_pow (hn : 1 ≤ N) (ht : 0 < t) (hu : t ≤ 1) (hb : 1 ≤ (N:ℝ)^K*t) :
    (core N t:ℝ)+1 ≤ 64*(N:ℝ)^(K+2) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have he : (N:ℝ)^2/t ≤ (N:ℝ)^(K+2) := by
    rw [div_le_iff₀ ht,pow_add,mul_comm (_^K),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hb
  linarith only [core_le hn ht hu,he,one_le_pow₀ hN (n := K+2)]

theorem core_sizes (hm : 60 ≤ N) (hn : n ≤ N) (hj : 2*l+6 ≤ n)
    (ht : 0 < t) (hu : t ≤ 1) (hs : s ≤ outer N t) :
    Sizes s (core N t) N (outer N t) n l := by
  have hw := (outer_le (by omega : 1 ≤ N) ht hu).1
  have he := Nat.le_mul_of_pos_left (outer N t) (by omega : 0 < N)
  refine ⟨hj,hm,hn,hw,?_,?_⟩
  · unfold core
    linarith
  unfold core
  linarith

end Soft
end Kitaev
