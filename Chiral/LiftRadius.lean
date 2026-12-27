module

public import Chiral.ConeSpin

/-!
# Choosing a single ball for an arbitrary localized summand
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Soft
open Majorana Swap FluxBound Paths Shell Matter Bloch Grid
open scoped MatrixOrder

variable {x y x₀ y₀ κ t u ε : ℝ} {z w α β : ℂ}
variable {L : ℕ} [NeZero L] {k : Gauge L} {p q : Cell L} {i j : Pin L}
variable {s r : ℕ} {a b : Bool}

open Scale
variable {X P : Obs L} {m A B v : ℝ} {D N l : ℕ}
set_option synthInstance.maxSize 1024

def ballCut (N : ℕ) (v : ℝ) := ⌈N*v⌉₊
def wide (N : ℕ) (v : ℝ) := 3*((N:ℝ)*v)

theorem wide_le (hN : 1 ≤ N) (hv : 1 ≤ v) :
    1 ≤ wide N v ∧ (ballCut N v:ℝ)+1 ≤ wide N v := by
  have he : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := one_le_mul_of_one_le_of_one_le he hv
  have hh := Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)*v by linarith)
  unfold wide ballCut
  constructor <;> linarith

theorem ball_fits (hN : 1 ≤ N) (ht : 0 < t) (hv : 1 ≤ v) (he : 0 ≤ ε)
    (hs : wide N v * (8*t+ε) ≤ 1/80) :
    ballCut N v ≤ outer N t ∧ scaledErr (ballCut N v) t ε ≤ 1/80 := by
  have hw := wide_le hN hv
  have hz := zero_le_one.trans hv
  have h : v*t ≤ 1 := by
    unfold wide at hs
    have hh : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hs,show 0 ≤ (N:ℝ)*v*ε by positivity,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ v*t by positivity)]
  exact ⟨Nat.ceil_mono ((le_div_iff₀ ht).mpr (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h)),(mul_le_mul_of_nonneg_right hw.2
      (by positivity : 0 ≤ 8*t+ε)).trans hs⟩

def nodeScale (N : ℕ) (v t : ℝ) := 10^36*(t*wide N v)^2
def nodePrice (N : ℕ) (v t ε A m : ℝ) := nodeScale N v t * (m + wide N v*(8*t+ε)*A)

theorem scale_limits (hN : 1 ≤ N) (ht : 0 < t) (hv : 1 ≤ v) :
    gain (ballCut N v) t ≤ nodeScale N v t ∧ t^2 ≤ nodeScale N v t := by
  have hw := wide_le hN hv
  unfold gain nodeScale
  exact ⟨by gcongr; exact hw.2,by
    apply (pow_le_pow_left₀ ht.le (le_mul_of_one_le_right ht.le hw.1) 2).trans
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩

theorem scale_error (hN : 1 ≤ N) (ht : 0 < t) (hv : 1 ≤ v) (he : 0 ≤ ε) (ha : 0 ≤ A)
    (hm : 0 ≤ m) : t^3*A ≤ nodePrice N v t ε A m := by
  have hw := (wide_le hN hv).1
  rw [pow_succ,mul_assoc]
  refine mul_le_mul (scale_limits hN ht hv).2 ?_ (by positivity)
    ((sq_nonneg _).trans (scale_limits hN ht hv).2)
  apply le_add_of_nonneg_of_le hm
  gcongr
  exact (show t ≤ 8*t+ε by linarith).trans (le_mul_of_one_le_left (by positivity) hw)

end Soft
end Kitaev
