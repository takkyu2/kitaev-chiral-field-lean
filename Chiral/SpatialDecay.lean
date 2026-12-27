module

public import Chiral.StoppedDrive
public import Chiral.DecayScale

/-!
# Uniform rates and constants for the physical spin path
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace WeakSpin
open Filter Majorana FluxBound Paths Shell Matter Bloch Iteration Scale Soft PlaneSpin Thermal Schedule Coupled
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {D : Frame (Space L)} {B : Triple}
variable {a b c d e g u v x y z q r τ η β M : ℝ}
variable {Q : Input} {C F : ℝ} {s : Cell L → ℝ}
open Topology FinalStep

namespace Input
variable (Q : Input)

def spatialRate := min Q.rate (Q.model.drive.allRate Q.gap)
def spatialBound := Q.bound + |Q.model.drive.allFront Q.gap|

theorem spatial_full : Q.bound ≤ Q.spatialBound := le_add_of_nonneg_right (abs_nonneg _)
theorem spatial_pos : 0 < Q.spatialBound := Q.bound_pos.trans_le Q.spatial_full
theorem spatial_front : Q.model.drive.allFront Q.gap ≤ Q.spatialBound :=
  (le_abs_self _).trans (le_add_of_nonneg_left Q.bound_pos.le)

theorem spatial_decay {A B a b : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hba : b ≤ a) (k : ℕ) :
    A*Real.exp (-(a*k)) ≤ B*Real.exp (-(b*k)) := by
  apply (mul_le_mul_of_nonneg_left _ hA).trans (mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg k)))

theorem spatial_local (hn : 0 ≤ Q.cost) (L : ℕ) :
    Q.cost*Real.exp (-(Q.model.drive.rate Q.gap*L)) ≤
      Q.spatialBound*Real.exp (-(Q.spatialRate*L)) :=
  (Q.decay_le hn L).trans (spatial_decay Q.bound_pos.le Q.spatial_full (min_le_left _ _) L)

theorem spatial_correlation {a : ℝ} {k : ℕ} (ha : 0 ≤ a)
    (hh : a ≤ Q.model.drive.allFront Q.gap * Real.exp (-(Q.model.drive.allRate Q.gap * k))) :
    a ≤ Q.spatialBound * Real.exp (-(Q.spatialRate * k)) :=
  hh.trans (spatial_decay (nonneg_of_mul_nonneg_left (ha.trans hh) (Real.exp_pos _))
    Q.spatial_front (min_le_right _ _) _)

end Input

theorem Range.spatial_width (h : Range Q q) (hL : 2 ≤ L) (hn : 0 ≤ Q.cost) :
    Q.unit*(2*Q.model.drive.bill*L^2*(Q.cost*Real.exp (-(Q.model.drive.rate Q.gap*L)))) ≤
      Q.spatialBound*Q.energy*L^2*Real.exp (-(Q.spatialRate*L)) := by
  have he := h.pos
  have hb := Q.bound_pos
  apply (h.width_le hL hn).trans
  apply Input.spatial_decay (by positivity) _ (min_le_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Q.spatial_full he.le)
    (by positivity)

end WeakSpin
end Kitaev
