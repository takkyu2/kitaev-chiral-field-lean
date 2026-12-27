module

public import Chiral.Reduced

/-!
# Real energies below the perturbed third level
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Coupled
open Paths Bloch Patch FluxBound Matter Swap
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {x y J κ e : ℝ} {h : Triple}

def offsetH (L : ℕ) [NeZero L] (x y κ e : ℝ) := exactH L x y κ - e • (1:Obs L)

def ray (L : ℕ) [NeZero L] (x y κ e : ℝ) := reduced (flat L) (offsetH L x y κ e) (2*barrier)

theorem off_comm : Commute (offsetH L x y κ e) (flat L) :=
  (base_flat _ _).sub_left ((Commute.one_left _).smul_left _)

theorem ray_kill : ray L x y κ e * flat L = 0 := reduced_kill (flat_proj _) _ _

theorem kill_ray : flat L * ray L x y κ e = 0 := kill_reduced (flat_proj _) _ _

theorem twice_pos : 0 < 2 * barrier := by linarith [barrier_pos]

theorem ray_left (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) :
    offsetH L x y κ e * ray L x y κ e = 1-flat L :=
  reduced_left (flat_proj _) off_comm twice_pos (off_flat hL hl hx hy hm he)

theorem ray_right (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) :
    ray L x y κ e * offsetH L x y κ e = 1-flat L :=
  reduced_right (flat_proj _) off_comm twice_pos (off_flat hL hl hx hy hm he)

theorem ray_nonneg (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) :
    0 ≤ ray L x y κ e := reduced_nonneg (flat_proj _) twice_pos (off_flat hL hl hx hy hm he)

theorem ray_norm (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) :
    ‖ray L x y κ e‖ ≤ 400000 := by
  have hv := reduced_le (flat_proj _) twice_pos (off_flat hL hl hx hy hm he)
  rwa [show (2*barrier)⁻¹ = 400000 by norm_num [barrier]] at hv

theorem ray_flux (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ refEnergy L x y κ + slack L) (s : Cell L) :
    Commute (ray L x y κ e) (W s) := by
  have hc : Commute (offsetH L x y κ e) (W s) :=
    (base_W _ _ _).sub_left ((Commute.one_left _).smul_left _)
  exact (reduced_comm hc.symm (vacuum_commute (fun t _ => W_W s t)) twice_pos
    (off_flat hL hl hx hy hm he)).symm

theorem below_third (hL : 2^246 ≤ L) (hl : Even L) (hx : Near x) (hy : Near y)
    (hm : |κ| ≤ maxMass 80) (he : e ≤ E (total L x y J h κ) 3) :
    0 ≤ ray L x y κ e ∧ ‖ray L x y κ e‖ ≤ 400000 ∧
    ray L x y κ e * offsetH L x y κ e = 1-flat L ∧
    offsetH L x y κ e * ray L x y κ e = 1-flat L ∧
    ∀ s, Commute (ray L x y κ e) (W s) := by
  have hu := threshold hL hl hx hy hm he
  exact ⟨ray_nonneg hL hl hx hy hm hu,ray_norm hL hl hx hy hm hu,
    ray_right hL hl hx hy hm hu,ray_left hL hl hx hy hm hu,ray_flux hL hl hx hy hm hu⟩

end Coupled
end Kitaev
