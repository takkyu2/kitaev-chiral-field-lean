module

public import Chiral.Pads

/-!
# Summable nested families of occupation tests on the torus
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Shell
open Majorana FluxBound Matter Paths
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {g : Gauge L} {A : Op (Pin L)}
variable {r : ℕ → ℕ} {F : ℕ → Op (Pin L)} {w : ℕ → ℝ}

def windows (F : ℕ → Op (Pin L)) (r : ℕ → ℕ) (p : Cell L) (j : ℕ) :=
  test (F j) (pad p (r j))

structure Cover (A : Op (Pin L)) (F : ℕ → Op (Pin L)) (r : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  herm : star A = A
  skew : Aᵀ = -A
  positive : ∀ j, 0 < w j
  grows : ∀ j, 10*w j ≤ w (j+1)
  unit : ∀ j, F j * star (F j) ≤ 1
  cost : ∀ j, area (r j) • (F j * star (F j)) ≤ w j • energyPart A

def chosen (F : ℕ → Op (Pin L)) (r : ℕ → ℕ) (p : Cell L) (j : ℕ) :=
  sweep (windows F r p) (j+1)

namespace Cover

theorem tests (h : Cover A F r w) : Tests (windows F r) :=
  fun _p j => ⟨test_nn _ (pad_proj _ _).nonneg,
    (test_le _ (proj_le (pad_proj _ _))).trans (h.unit j)⟩

theorem proj (h : Cover A F r w) (p : Cell L) (j : ℕ) : IsStarProjection (chosen F r p j) :=
  h.tests.project p _

theorem larger (h : Cover A F r w) (p : Cell L) (j : ℕ) :
    chosen F r p j ≤ chosen F r p (j+1) :=
  (h.tests.increase p (j+1)).more

theorem total (h : Cover A F r w) (j : ℕ) :
    ∑ p, chosen F r p j ≤ (8*w j) • energyPart A :=
  h.tests.sum_bound (part_pos h.herm) (h.positive 0).le h.grows
    (fun i => (test_sum _ _).trans (h.cost i)) j

theorem empty (h : Cover A F r w) (p : Cell L) (j : ℕ) :
    ∃ R, Empty R (form leg (chosen F r p j)) := by
  have hp := h.positive j
  apply local_empty h.herm h.skew (legs L) (by positivity : 0 < (8*w j)⁻¹) (h.proj _ _)
  have hl := (Finset.single_le_sum (f := fun p => chosen F r p j)
    (fun p _ => (h.proj p j).nonneg) (Finset.mem_univ p)).trans (h.total j)
  exact (smul_le_smul_of_nonneg_left hl (by positivity : 0 ≤ (8*w j)⁻¹)).trans_eq
    (inv_smul_smul₀ (by positivity) _)

theorem matter (h : Cover A F r w) (j : ℕ) :
    ∑ p, form leg (chosen F r p j) ≤ (8*w j) •
      (form leg A - floorEnergy A • (1:Obs L)) := by
  rw [← map_sum,(legs L).excess h.herm h.skew,← form_real]
  exact form_mono _ (h.total j)

end Cover

end Shell
end Kitaev
