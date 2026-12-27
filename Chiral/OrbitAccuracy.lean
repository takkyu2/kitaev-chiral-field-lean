module

public import Chiral.OrbitRadius

/-!
# Arbitrary inverse powers at a fixed polynomial energy scale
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

def priceConst (c : ℝ) (n : ℕ) := 10^6*64^2*(60^n+2*c)

theorem price_small (hc : 0 ≤ c) (hN : 1 ≤ N) (hn : D+2*K+6 ≤ n)
    (ha : priceConst c n ≤ N) (ht : 0 < t) (hu : t ≤ 1) (hb : 1 ≤ (N:ℝ)^K*t) :
    price c t (core N t) N (outer N t) n ≤ 1/(N:ℝ)^D := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hw : (N:ℝ) ≤ t * outer N t := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp (outer_le hN ht hu).2.1
  have hs : spent c t n (outer N t) ≤ c/(N:ℝ)^n := by
    unfold spent; gcongr
  unfold price
  calc
    _ ≤ 10^6*(64*(N:ℝ)^(K+2))^2*(N*((60/(N:ℝ))^n)+2*N*(c/(N:ℝ)^n)) := by
      have hv := core_pow hN ht hu hb
      have he : (N:ℝ)+1 ≤ 2*N := by linarith
      have hj : 0 ≤ spent c t n (outer N t) := by unfold spent; positivity
      gcongr
      exact le_mul_of_one_le_left (by positivity) h
    _ = priceConst c n * (N:ℝ)^(2*K+5) / (N:ℝ)^n := by
      rw [priceConst,div_pow,pow_add,show 2*K=K*2 by omega,pow_add (N:ℝ) (K*2),pow_mul]
      ring
    _ ≤ (N:ℝ) * (N:ℝ)^(2*K+5) / (N:ℝ)^n := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (N:ℝ),
        ← pow_succ,← pow_add]
      exact pow_le_pow_right₀ h (by omega)

theorem prices (K D l : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ (N:ℝ)^K*t →
    ∃ n c, MaskCost n c ∧ price c t (core N t) N (outer N t) n ≤ 1/(N:ℝ)^D ∧
      ∀ s ≤ outer N t, Sizes s (core N t) N (outer N t) n l := by
  let n := 2*l+D+2*K+6
  obtain ⟨c,hc⟩ := mask_cost_exists (show 0 < n by unfold n; omega)
  filter_upwards [Filter.eventually_ge_atTop n,Filter.eventually_ge_atTop 60,
    Filter.eventually_ge_atTop ⌈priceConst c n⌉₊] with N hn hN h
  intro t ht hu hb
  exact ⟨n,c,hc,price_small hc.pos (by omega) (by unfold n; omega)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr h)) ht hu hb,
    fun _ hs => core_sizes hN hn (by unfold n; omega) ht hu hs⟩

end Soft
end Kitaev
