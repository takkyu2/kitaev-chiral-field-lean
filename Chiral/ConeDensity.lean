module

public import Chiral.ConeWeight

/-!
# A uniform bound on the fraction of low-energy states
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Grid Bloch
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {k : Gauge L} {x y κ t u : ℝ} {m : ℕ}

omit [NeZero L] in
theorem reciprocal_length (hu : 0 < u) (hv : u ≤ 1) (hL : 1 ≤ L*u) :
    ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ 1 ≤ m*u ∧ m*u ≤ 2 := by
  let m := ⌈1/u⌉₊
  refine ⟨m,Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ((div_le_iff₀ hu).mpr hL),
    (div_le_iff₀ hu).mp (Nat.le_ceil _),?_⟩
  have hh : (m:ℝ) < 1/u + 1 := Nat.ceil_lt_add_one (by positivity)
  have he := mul_le_mul_of_nonneg_right hh.le hu.le
  rw [add_mul,div_mul_cancel₀ _ hu.ne'] at he
  linarith

theorem disk_density (hx : Near x) (hy : Near y) (hu : 0 < u) (hv : u ≤ 1) (hL : 1 ≤ L*u)
    (k : Gauge L) (κ : ℝ) :
    ((L:ℝ)^2)⁻¹ * (∑ i, disk u (bandHalf k x y κ i)) ≤ 4*10^12*u^2 := by
  obtain ⟨m,hm,hl,hs,ht⟩ := reciprocal_length hu hv hL
  have he := cone_weight hx hy hu hm ht hl k κ
  have h₁ : 1 ≤ ((m:ℝ)*u)^2 := one_le_pow₀ hs
  have h₂ : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [inv_mul_le_iff₀ (by positivity : 0 < (L:ℝ)^2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^4)
  apply he.trans
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((L:ℝ)*m)^2)]

end Shell
end Kitaev
