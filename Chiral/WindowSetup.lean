module

public import Chiral.EnergyScale
public import Chiral.TransferScale
public import Chiral.ParityScale

/-!
# Scalar choices for the relative form estimate
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {r s j m n d l L : ℕ} {t u C e a b g : ℝ}

/-- These tests involve only the initial scale, with no spin or spectral data. -/
structure Setup (r n m d : ℕ) (C t e v : ℝ) : Prop where
  cutoff : MaskCost n C
  steps : 68 ≤ n
  order : n ≤ m
  depth : n ≤ d
  extent : 64*m*d ≤ r
  length : 0 ≤ v
  reach : 8*v ≤ r
  frequency : 0 < t
  ceiling : t ≤ barrier
  energy : 0 < e
  smooth : initialCost C t r m n d ≤ 1/64
  moments : momentError n (bandwidth r t) e ≤ 1/64

variable {v : ℝ}

theorem Setup.radius_pos (h : Setup r n m d C t e v) : 0 < r := by
  have hm := h.steps.trans h.order
  have hd := h.steps.trans h.depth
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) h.extent

theorem Setup.freq (h : Setup r n m d C t e v) (j : ℕ) : threshold t j ≤ 1 :=
  (threshold_le h.frequency.le j).trans (h.ceiling.trans (by norm_num [barrier]))

def fits (L r : ℕ) (t g : ℝ) : Prop :=
  32*r ≤ L ∧ 8 ≤ L*g ∧ paritySize r t g ≤ L

def shellRemainder (L r : ℕ) (a : ℝ) := 2*a*(512*r:ℝ)^3/L

theorem fits_large (r : ℕ) (t : ℝ) (hg : 0 < g) :
    ∀ᶠ L : ℕ in Filter.atTop, fits L r t g := by
  have he := Filter.eventually_ge_atTop (32*r)
  let M := max (8/g) (paritySize r t g)
  filter_upwards [he,Filter.eventually_ge_atTop ⌈M⌉₊] with L hl ht
  have hn : M ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  exact ⟨hl,(div_le_iff₀ hg).mp (le_trans (le_max_left _ _) hn),le_trans (le_max_right _ _) hn⟩

end Shell
end Kitaev
