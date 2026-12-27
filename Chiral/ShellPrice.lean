module

public import Chiral.ModeMask
public import Chiral.ShellCost

/-!
# A volume-independent budget on all shells at once
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths Bloch
open scoped MatrixOrder

def radius (r j : ℕ) := r*16^j
def buffer (r j : ℕ) := 8*radius r j
def threshold (t : ℝ) (j : ℕ) := t/8^j
def budget (r : ℕ) (t : ℝ) (j : ℕ) := 4*area r/t*2048^j

variable {n : Type} [Fintype n] [DecidableEq n] {A : Op n}
variable {L : ℕ} [NeZero L] {x y κ t : ℝ} {j r : ℕ}

theorem radius_inc (r : ℕ) : Monotone (radius r) :=
  fun _ _ h => Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide) h)

theorem buffer_inc (r : ℕ) : Monotone (buffer r) :=
  fun _ _ h => Nat.mul_le_mul_left 8 (radius_inc r h)

theorem threshold_pos (ht : 0 < t) (j : ℕ) : 0 < threshold t j := by
  unfold threshold; positivity

theorem budget_pos (ht : 0 < t) (r j : ℕ) : 0 < budget r t j := by
  have := area_pos r
  unfold budget; positivity

theorem radius_area (r j : ℕ) : area (radius r j) ≤ area r * 256^j := by
  have he : (1:ℝ) ≤ 16^j := one_le_pow₀ (by norm_num)
  unfold area radius
  push_cast
  rw [show (256:ℝ) = 16^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul,mul_assoc,
    ← mul_pow]
  gcongr
  linarith

theorem budget_area (ht : 0 < t) (r j : ℕ) :
    area (radius r j) ≤ budget r t j * threshold t j := by
  apply (radius_area r j).trans
  have hh : budget r t j * threshold t j = 4*(area r*256^j) := by
    rw [budget,threshold,show (2048:ℝ) = 256*8 by norm_num,mul_pow]
    field_simp
  rw [hh]
  have := area_pos r
  linarith [show 0 < area r * 256^j by positivity]

theorem budget_buffer (ht : 0 < t) (hb : t ≤ barrier) (r j : ℕ) :
    area (buffer r j) ≤ 8*budget r t j*(2*barrier) := by
  have he : area (buffer r j) ≤ 64*area (radius r j) := by
    unfold area buffer
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (radius r j)]
  have h' : (256:ℝ)^j ≤ 2048^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply le_trans he
  apply (mul_le_mul_of_nonneg_left (radius_area r j) (by norm_num : (0:ℝ) ≤ 64)).trans
  have ha := area_pos r
  calc
    _ ≤ 64*(area r*2048^j) := by gcongr
    _ = 8*budget r t j*(2*t) := by rw [budget]; field_simp; ring
    _ ≤ _ := by have := budget_pos ht r j; gcongr

def modeFilter (g : Gauge L) (x y κ t : ℝ) (j : ℕ) :=
  (chart (matrix_star g x y κ)).eval (mask (threshold t j))

theorem cover_modes (g : Gauge L) (x y κ : ℝ) (r : ℕ) (ht : 0 < t) :
    Cover (matrix g x y κ) (modeFilter g x y κ t) (radius r) (budget r t) := by
  have he (j : ℕ) := (chart (matrix_star g x y κ)).masked (threshold_pos ht j)
  refine ⟨matrix_star _ _ _ _,matrix_skew _ _ _ _,budget_pos ht r,?_,
    fun j => (he j).1,fun j => ?_⟩
  · intro j
    have := budget_pos ht r j
    unfold budget at *
    rw [pow_succ]
    linarith
  apply (smul_le_smul_of_nonneg_right (budget_area ht r j) (mul_star_self_nonneg _)).trans
  rw [mul_smul]
  exact smul_le_smul_of_nonneg_left (he j).2 (budget_pos ht r j).le

def masks (L : ℕ) [NeZero L] (x y κ t : ℝ) (g : Gauge L) := modeFilter g x y κ t

/-- Uniform through zero mass, for all scales, with no size dependence
in the prefactor. The radius and threshold are independently selectable. -/
theorem shell_price (hL : 2^246 ≤ L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ Patch.maxMass 80) (ht : 0 < t) (hb : t ≤ barrier) (r : ℕ) :
    ∃ P, Family (masks L x y κ t) (radius r) (buffer r) P ∧
      (∀ p, Nested (alarm P p)) ∧
      ∀ j, ∑ p, alarm P p j ≤ (8*budget r t j) • shifted L x y κ :=
  detectors hL hx hy hm (fun g => cover_modes g x y κ r ht) (buffer_inc r) (budget_buffer ht hb r)

end Shell
end Kitaev
