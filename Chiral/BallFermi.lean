module

public import Chiral.BallEnergy
public import Chiral.Cluster

/-!
# Gaussian filtering with both local norms and radii retained
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Kitaev

namespace Clustering
open Frequency Thermal Propagation Paths WeakSpin Claim Filter Topology
open scoped MatrixOrder

variable {L : ℕ} [NeZero L] {i j : Site L} {r s : ℕ}
variable {A B R H : Obs L} {D : Frame (Space L)} {Q : Input}
variable {a F e M g u v w t z : ℝ}

open Real

def prefactor (r s : ℕ) (a g : ℝ) :=
  128*((s:ℝ)+1)^2 * (1+g) + 6*(4+energyCost a r)

theorem prefactor_ge (r s : ℕ) (ha : 0 ≤ a) (hg : 0 ≤ g) : 2 ≤ prefactor r s a g := by
  have h₁ : 0 ≤ energyCost a r := by unfold energyCost; positivity
  unfold prefactor
  linarith only [h₁,show 0 ≤ 128*((s:ℝ)+1)^2 * (1+g) by positivity]

theorem fermi_bound (hd : 4 ≤ Fintype.card (Space L)) (hh : H.IsHermitian)
    (hf : Diagonalizes H D) (hg : 0 < g) (hgap : g ≤ E H 4 - E H 3)
    (hu : 0 < u) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hn : ‖A‖ ≤ 2*z) (hw : ‖band D*A*band D‖ ≤ 2*w*z)
    (hx : ‖bracket H A‖ ≤ energyCost a r * z)
    (h : ∀ t, ‖bracket B (evolve H t A)‖ ≤
      64*((s:ℝ)+1)^2 * ‖B‖ * z * exp (v*|t|-u)) :
    ‖band D * (A*B) * band D‖ ≤
      (prefactor r s a g * exp (-(exponent v g*u)) + 12*w)*z*‖B‖ := by
  have hs : 0 ≤ 64*((s:ℝ)+1)^2 * ‖B‖ * z := by positivity
  apply (fermi hd hh hf hg hgap (width_pos v hu) (ceiling_pos u) hs h).trans
  have ht := mul_le_mul hn (tail_bound v g hu.le) (tail_pos _ _).le (by positivity)
  have ha' : 0 ≤ energyCost a r := by unfold energyCost; positivity
  have hx' := mul_le_mul hx (ceiling_bound v g hu.le) (inv_nonneg.mpr (ceiling_pos _).le)
    (by positivity)
  have hp := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hw ht) hx') (norm_nonneg B)
  rw [Thermal.price,prefactor]
  linarith only [hp,speed_bound v hg.le hs hu.le]

end Clustering
end Kitaev
