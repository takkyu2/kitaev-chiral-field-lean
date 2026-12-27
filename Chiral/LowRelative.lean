module

public import Chiral.ExactRelative

/-!
# Relative stability for arbitrary spin terms killing the low-energy space
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana Swap FluxBound Paths Bloch Matter
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y κ t C a e v : ℝ} {r m n d N : ℕ}
variable {T : Cell L → Obs L}

def lossFactor (a e : ℝ) (N : ℕ) := 2*(10^12*a*N^22/e^3)

/-- All constants and exponents precede the thermodynamic limit. Neither
translation invariance of T nor any gap along a perturbed path is assumed. -/
theorem low_relative (K : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (e : ℝ), 0 < e → e ≤ 1 → 1 ≤ (N:ℝ)^K*e →
    ∀ x y κ : ℝ, Near x → Near y → κ ≠ 0 → |κ| ≤ Patch.maxMass 80 →
    ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], Even L →
    ∀ (T : Cell L → Obs L) (a : ℝ), 0 ≤ a →
    (∀ p, (T p).IsHermitian) → (∀ p, LocalSix p (T p) a ((N:ℝ)^8/e)) →
    (∀ p, ‖T p‖ ≤ a) →
    (∀ p, Kills (exactH L x y κ) (E (exactH L x y κ) 1+2*e) (T p)) →
    Bounds (∑ p, T p) (lossFactor a e N • aboveFirst (exactH L x y κ)) := by
  filter_upwards [setup_eventually K,Filter.eventually_ge_atTop 1] with N hv hN
  intro e he hu hb x y κ hx hy hk hκ
  obtain ⟨n,C,h⟩ := hv e he hu hb
  filter_upwards [room_large hx hy hk he (startRadius N e) (startThreshold N e)] with L hr
  intro inst hl T a ha hh ho hs hV
  have h₂ : 2 ≤ L := le_trans (by norm_num : 2 ≤ (2:ℕ)^246) hr.1
  apply (h.exact_relative hr hl hx hy hk hκ ha hh ho hs hV).mono
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (start_coeff hN he hu ha)
    (by norm_num : (0:ℝ) ≤ 2)) (first_lower (spinH_hermitian h₂ _ _ _ _))

end Shell
end Kitaev
